/* Windows x64, private static link of the Lean interpreter.
 * Its only native provider is the registry of Lean, Init and Std exports.
 * There are no process-wide overrides. Dynamic plugins are unsupported. */
#include <stdint.h>

extern int strcmp(const char *, const char *);
extern const char lf_names[];
extern const uint32_t lf_offsets[];
extern const uint32_t lf_count;
extern void *const lf_values[];

/* Adapt the two stages of Lean's Windows symbol search to one provider. */
int lf_providers(void *unused, const void **providers, uint32_t bytes, uint32_t *needed) {
    (void)unused;
    *needed = sizeof(void *);
    if (bytes >= sizeof(void *)) providers[0] = lf_names;
    return 1;
}

static void *lf_lookup(const void *provider, const char *key) {
    if (provider != lf_names) return 0;
    uint32_t low = 0, high = lf_count;
    while (low < high) {
        uint32_t mid = low + (high - low) / 2;
        int cmp = strcmp(key, lf_names + lf_offsets[mid]);
        if (cmp == 0) return lf_values[mid];
        if (cmp < 0) high = mid;
        else low = mid + 1;
    }
    return 0;
}

void *(*const lf_lookup_slot)(const void *, const char *) = lf_lookup;

#include <lean/lean.h>

/* Private to the pinned Windows x64 toolchain. */
typedef struct {
    uint32_t attributes, created[2], accessed[2], written[2], high, low;
} lf_attributes;

__declspec(dllimport) int __stdcall GetFileAttributesExW(
    const uint16_t *, int, lf_attributes *);
__declspec(dllimport) int __stdcall MultiByteToWideChar(
    unsigned, unsigned, const char *, int, uint16_t *, int);

lean_obj_res lf_file_stamp(b_lean_obj_arg path, size_t size) {
    uint16_t wide[4096];
    lf_attributes data;
    if (!MultiByteToWideChar(65001, 8, lean_string_cstr(path), -1, wide, 4096)
        || !GetFileAttributesExW(wide, 0, &data)
        || (data.attributes & 0x410)
        || (data.low | ((uint64_t)data.high << 32)) != size) {
        return lean_io_result_mk_ok(lean_box_uint64(0));
    }
    return lean_io_result_mk_ok(lean_box_uint64(
        data.written[0] | ((uint64_t)data.written[1] << 32)));
}

uint8_t lf_linked(b_lean_obj_arg symbol) {
    return lf_lookup(lf_names, lean_string_cstr(symbol)) != 0;
}

/* Windows x64 WIN32_FIND_DATAW. This build is pinned to the same ABI as Lean. */
typedef struct {
    lf_attributes info;
    uint32_t reserved[2];
    uint16_t name[260], alternate[14];
} lf_find;
_Static_assert(sizeof(lf_find) == 592, "unexpected find data ABI");

__declspec(dllimport) void *__stdcall FindFirstFileExW(
    const uint16_t *, int, lf_find *, int, void *, unsigned);
__declspec(dllimport) int __stdcall FindNextFileW(void *, lf_find *);
__declspec(dllimport) int __stdcall FindClose(void *);
__declspec(dllimport) int __stdcall WideCharToMultiByte(
    unsigned, unsigned, const uint16_t *, int, char *, int, const char *, int *);

lean_obj_res lf_directory_ok(b_lean_obj_arg pattern, b_lean_obj_arg entries) {
    uint16_t wide[4096];
    if (!MultiByteToWideChar(65001, 8, lean_string_cstr(pattern), -1, wide, 4096))
        return lean_io_result_mk_ok(lean_box(0));
    lf_find f;
    void *search = FindFirstFileExW(wide, 1, &f, 0, 0, 0);
    if (search == (void *)(intptr_t)-1) return lean_io_result_mk_ok(lean_box(0));
    size_t found = 0, count = lean_array_size(entries);
    do {
        char name[1041];
        if (f.info.attributes & 0x410) continue;
        if (!WideCharToMultiByte(65001, 0x80, f.name, -1, name, sizeof(name), 0, 0)) continue;
        size_t lo = 0, hi = count;
        while (lo < hi) {
            size_t mid = lo + (hi - lo) / 2;
            b_lean_obj_arg item = lean_array_get_core(entries, mid);
            int cmp = strcmp(name, lean_string_cstr(lean_ctor_get(item, 0)));
            if (!cmp) {
                b_lean_obj_arg pair = lean_ctor_get(item, 1);
                uint64_t size = f.info.low | ((uint64_t)f.info.high << 32);
                uint64_t time = f.info.written[0] | ((uint64_t)f.info.written[1] << 32);
                if (lean_unbox_uint64(lean_ctor_get(pair, 0)) == size &&
                    lean_unbox_uint64(lean_ctor_get(pair, 1)) == time)
                    ++found;
                break;
            }
            if (cmp < 0) hi = mid;
            else lo = mid + 1;
        }
    } while (found < count && FindNextFileW(search, &f));
    FindClose(search);
    return lean_io_result_mk_ok(lean_box(found == count));
}

__declspec(dllimport) void __stdcall GetSystemTimePreciseAsFileTime(uint64_t *);
lean_obj_res lf_before_import(void) {
    uint64_t now;
    GetSystemTimePreciseAsFileTime(&now);
    return lean_io_result_mk_ok(lean_box_uint64(now));
}
