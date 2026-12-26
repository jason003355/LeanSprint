// LeanSprint: mapped, read-only pack of the original v2 dependency files.
// A lookup succeeds only at the exact saved address. The kernel, file header
// checks and deserializer remain those of the pinned Lean release.
class lf_regions {
    struct entry { uint64_t offset, size, modified, base; bool valid = false; mutable bool mapped = false; };
    std::unordered_map<std::string, entry> index;
    HANDLE mapping = nullptr;
    HANDLE file = INVALID_HANDLE_VALUE;

    void validate(std::string const & dir) {
        const auto pattern = dir + "*";
        wchar_t wide[4096];
        if (!MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, pattern.c_str(), -1, wide, 4096)) return;
        WIN32_FIND_DATAW f;
        HANDLE h = FindFirstFileExW(wide, FindExInfoBasic, &f, FindExSearchNameMatch, nullptr, 0);
        if (h == INVALID_HANDLE_VALUE) return;
        do {
            if (f.dwFileAttributes & (FILE_ATTRIBUTE_DIRECTORY | FILE_ATTRIBUTE_REPARSE_POINT)) continue;
            char name[1041];
            if (!WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, f.cFileName, -1, name, sizeof(name), nullptr, nullptr)) continue;
            auto it = index.find(dir + name);
            if (it == index.end()) continue;
            auto & e = it->second;
            e.valid = e.size == (uint64_t(f.nFileSizeHigh) << 32 | f.nFileSizeLow)
                && e.modified == (uint64_t(f.ftLastWriteTime.dwHighDateTime) << 32 | f.ftLastWriteTime.dwLowDateTime);
        } while (FindNextFileW(h, &f));
        FindClose(h);
    }

    void open() {
        wchar_t path[32768];
        DWORD length = GetEnvironmentVariableW(L"LEANSPRINT_REGION_FILE", path, 32768);
        if (!length || length >= 32768) return;
        file = CreateFileW(path, GENERIC_READ, FILE_SHARE_READ, nullptr,
                           OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, nullptr);
        if (file == INVALID_HANDLE_VALUE) return;
        struct { char id[8]; uint64_t n, pos, len; } h;
        LARGE_INTEGER size;
        DWORD read;
        if (!GetFileSizeEx(file, &size) || !ReadFile(file, &h, sizeof(h), &read, nullptr)
            || read != sizeof(h) || memcmp(h.id, "LFREG01", 8) != 0
            || h.n > 500000 || h.pos % 65536 || h.len > 128 * 1024 * 1024
            || h.pos > static_cast<uint64_t>(size.QuadPart)
            || h.len != static_cast<uint64_t>(size.QuadPart) - h.pos) return;
        std::vector<char> data(h.len);
        LARGE_INTEGER pos;
        pos.QuadPart = h.pos;
        if (!SetFilePointerEx(file, pos, nullptr, FILE_BEGIN)
            || !ReadFile(file, data.data(), DWORD(h.len), &read, nullptr) || read != h.len) return;
        size_t i = 0;
        index.reserve(h.n);
        for (size_t n = 0; n < h.n; ++n) {
            if (i + 116 > data.size()) return;
            uint32_t len;
            memcpy(&len, data.data() + i, 4);
            entry e;
            memcpy(&e, data.data() + i + 4, 24);
            memcpy(&e.base, data.data() + i + 108, 8);
            i += 116;
            if (!len || len > 32768 || i + len > data.size() || !e.offset || e.offset % 65536 ||
                e.offset >= h.pos || e.size <= sizeof(olean_header) || e.size > h.pos - e.offset)
                return;
            index.emplace(std::string(data.data() + i, len), e);
            i += len;
        }
        if (i != data.size() || index.size() != h.n) return;
        // A cold graph build holds this exact pack open and verifies the
        // complete package snapshot on both sides of the build. All children
        // read the same sealed snapshot instead of enumerating each directory.
        if (GetEnvironmentVariableW(L"LEANSPRINT_TABLES", nullptr, 0)) {
            for (auto & item : index) item.second.valid = true;
        } else {
            std::unordered_map<std::string, bool> directories;
            for (auto const & item : index) {
                const auto & path = item.first;
                auto directory = path.substr(0, path.rfind('\\') + 1);
                directories.emplace(directory, true);
            }
            for (auto const & dir : directories) validate(dir.first);
        }
        // v2 only, with every dependency already at its saved address. The
        // pinned reader returns the saved pointer without a single write.
        // FILE_MAP_COPY reserves commit for the full file per process.
        mapping = CreateFileMappingW(file, nullptr, PAGE_READONLY, 0, 0, nullptr);
    }

public:
    lf_regions() { open(); }
    ~lf_regions() {
        if (mapping) CloseHandle(mapping);
        if (file != INVALID_HANDLE_VALUE) CloseHandle(file);
    }
    char * read(std::string path, size_t & size) const {
        if (!mapping) return nullptr;
        std::replace(path.begin(), path.end(), '/', '\\');
        auto it = index.find(path);
        if (it == index.end()) return nullptr;
        auto const & e = it->second;
        if (!e.valid) return nullptr;
        auto addr = reinterpret_cast<void *>(e.base);
        char * p = static_cast<char *>(MapViewOfFileEx(mapping, FILE_MAP_READ, DWORD(e.offset >> 32),
            DWORD(e.offset), e.size, addr));
        if (!p) return nullptr;
        olean_header header, expected = {};
        memcpy(&header, p, sizeof(header));
        if (p != addr || header.base_addr != e.base || header.version != 2
            || memcmp(header.marker, expected.marker, sizeof(header.marker))
            || header.flags != expected.flags
            || strncmp(header.githash, LEAN_GITHASH, sizeof(header.githash))) {
            UnmapViewOfFile(p);
            return nullptr;
        }

        std::atomic_ref<bool>(e.mapped).store(true);
        size = e.size;
        return p;
    }
    bool present(std::string path) const {
        if (!mapping) return false;
        std::replace(path.begin(), path.end(), '/', '\\');
        auto it = index.find(path);
        return it != index.end() && it->second.valid;
    }

    uint64_t offset(b_obj_arg region) const {
        if (!mapping) return 0;
        std::string path(lean_string_cstr(lean_ctor_get(region, 0)));
        std::replace(path.begin(), path.end(), '/', '\\');
        auto it = index.find(path);
        if (it == index.end()) return 0;
        auto const & e = it->second;
        if (!e.valid || !std::atomic_ref<bool>(e.mapped).load() ||
            lean_ctor_get_usize(region, 2) != e.size || lean_ctor_get_usize(region, 3) != e.base)
            return 0;
        return e.offset;
    }
};

static lf_regions const & lf_library() {
    static lf_regions cache;
    return cache;
}

extern "C" LEAN_EXPORT uint64_t leansprint_region_offset(b_obj_arg region) {
    return lf_library().offset(region);
}

extern "C" LEAN_EXPORT uint8_t leansprint_packed_path(b_obj_arg file) {
    return lf_library().present(lean_string_cstr(file));
}
