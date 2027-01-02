# Work from the written proof

Start with a trusted local copy. Keep the index and plans private. The index contains local paths and the plans can contain manuscript material. Define `LF` as the absolute path to `scripts/lean_batch.py`.

## Read a PDF

The optional PyMuPDF package supplies local text extraction and page images. Run from the project root and use a new temporary directory for the images.

```sh
python "$LF" paper ../paper.pdf
python "$LF" paper ../paper.pdf --pages 2,5-7 --images ../pages
python "$LF" paper ../paper.pdf --map ranges.json --out ../paper.json
python "$LF" paper ../paper.json --label choice
```

The first command lists physical pages, starting lines, possible headings and extraction warnings. Page 1 is the first page in the PDF, including any cover. The second prints selected pages with line numbers counted from the beginning of the document. Omit `--images` to print text alone. Use those global line numbers in the range map below. A heading match is a place to look. Check the paper's sections, unnumbered arguments and appendices against the requested scope.

Read each critical formula on the original page. Hidden OCR layers can omit an entire display, reverse signs or lose subscripts. `inspect_images` identifies pages with detected problems. A clean extraction can still contain mistakes. On an image-only page, work from the image and record its page reference. A range of empty lines is rejected. Remove temporary page images after review.

## Index a manuscript

For TeX, use a single UTF-8 source file with labeled theorem, lemma, proposition or corollary environments and proof blocks. The reader does not run TeX or expand includes. Check the labels and notes against the manuscript.

```sh
python "$LF" paper ../paper.tex --links links.md --out ../paper.json
python "$LF" paper ../paper.json --label lem:total
python "$LF" paper ../revision.tex --links links.md --previous ../paper.json --out ../revision.json
```

A [link table](../examples/revision/draft/links.md) uses one paper label in backticks per row and a Lean declaration as link text. Paths are relative to the project root. A unique declaration suffix works. The index ignores old line anchors and checks the names against the current sources.

Use `--map ranges.json` for PDFs, informal arguments, plain text or custom environments. The keys are local IDs. Line numbers are inclusive, starting at 1. For a label already recognized in TeX, provide just `lean` when adding a binding. An explicit `Module#*` binds a passage to every goal in that file.

```json
{
  "choice": {
    "statement": [3, 5],
    "proofs": [[7, 15], [18, 21]],
    "lean": ["Paper.Bounds#Paper.choice"],
    "depends": []
  }
}
```

`--previous` compares text, links and dependencies across both indexes, including removed labels. Inspect `changed`, `downstream` and `review`. A changed PDF file sets `pdf_changed` even when its extracted text is identical. Revisit the page images. Text comparison can miss a changed definition outside the indexed regions. A graph of references also misses implicit mathematical dependencies. Use the [claim audit](review.md) and check the paper separately.

## Use passages in the proof loop

- For a new [claim map](formalization.md), run `python "$LF" draft claims.json --paper ../paper.json`. Use the same source for both files and align claim IDs with indexed labels.
- For a large draft, use `work ../pass1 --worker alice --group 4 --limit 24 --facts 4 --source --paper ../paper.json` or `brief ../pass1 --attempts --source --paper ../paper.json`. See [project workflow](projects.md).
- Read an explicit `goals[].paper` link in `paper.excerpts`. A separate `related_claims` entry identifies nearby results that import the module. The path is a reading hint based on the graph at indexing time. Confirm its relevance. Follow truncated passages with `paper INDEX --label LABEL`.
- Refresh the index when the paper changes. Rebuild it when using new declaration names or moved modules.

## Build a draft without retyping shared code

From a project with a pinned toolchain and a supported [Lake TOML layout](compiler.md), write a small plan such as `../blocks.json`.

```json
{
  "blocks": {
    "start": "import Paper.Base\n\nnamespace Paper\n",
    "end": "end Paper\n"
  },
  "modules": {
    "Paper.Left": [
      {"use": "start"},
      "theorem left (n : Nat) : n = n := by sorry\n",
      {"use": "end"}
    ],
    "Paper.Right": [
      {"use": "start"},
      "theorem right (a b : Nat) : a + b = b + a := by sorry\n",
      {"use": "end"}
    ]
  }
}
```

```sh
python "$LF" compose --plan ../blocks.json --out ../draft
python "$LF" compose --pack Paper --out ../existing.json
```

`--plan` copies the library's Lean sources, `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` into a new directory outside the project. A listed module supplies its entire new text. Check `replaced` and review the diff. `--pack` factors repeated lines in existing modules or whole subtrees and checks they reassemble as the same decoded text. Both commands require a new destination.

A fragment can also be `{"from":"Paper.Old","lines":[3,10],"replace":{"oldBound":"newBound"}}`. The source is the original checkout. Omit `lines` for the full file. Every substitution is literal, including occurrences inside comments. The tool verifies matches and preserves the order of fragments. Only Lean can check the assembled code. Use `port` from the new draft checkout to begin checking.

## Group short files in a new draft

When a new proof has many small files loading the same imports, run `plan Paper --json` to see the dependency chain. If the task permits moving modules, put an explicit layout in `../layout.json`.

```json
{
  "groups": {
    "Paper.Model": ["Paper.Objects", "Paper.Law"],
    "Paper.Bounds": ["Paper.Step", "Paper.Main"],
    "Paper": ["Paper"]
  }
}
```

Run `python "$LF" compose --plan ../layout.json --out ../grouped`. Each key names a destination module. List every source of every library once. Within a group place prerequisites first. Keep each file in its original library. Use legacy sources with one plain import per line and separate comment lines.

The command rewrites local imports, preserves proof bodies and checks for cycles. Only the new directory uses the new layout. Review `relocated` and update the coverage map. A group can expose extra names, change instance selection or collide with private helpers. Run the independent build and compare the public statements with the paper. Keep established module paths when clients rely on them.
