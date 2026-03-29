# Blueprint Commands

This repository uses `LeanArchitect` together with a repo-local wrapper:

```sh
./scripts/blueprint.sh <command> [target]
```

This document describes the command surface that is intended for day-to-day use.

## Quick Start

Normal Lean checking of one module:

```sh
lake build OpenCLean.Solution
```

Blueprint extraction for one module:

```sh
./scripts/blueprint.sh build OpenCLean.Solution
```

Full blueprint rebuild:

```sh
./scripts/blueprint.sh all
```

## Main Wrapper

### `./scripts/blueprint.sh build [target]`

Build LeanArchitect extraction artifacts.

- No target:

  ```sh
  ./scripts/blueprint.sh build
  ```

  Runs:

  ```sh
  lake build :blueprint
  ```

- With target:

  ```sh
  ./scripts/blueprint.sh build OpenCLean.Solution
  ./scripts/blueprint.sh build OpenCLean.Folder.SubFolder.Deep.Nested.Very.Example
  ```

  Runs:

  ```sh
  lake build <target>:blueprint
  ```

Rules:

- `target` must be a Lean module path, not a filesystem path.
- Use `OpenCLean.Solution`, not `OpenCLean/Solution.lean`.
- If you pass a target without `:blueprint`, the wrapper adds it automatically.

What it does:

- Regenerates `blueprint/src/content.tex` from the current Lean file tree.
- Builds LeanArchitect `.tex` extraction output under `.lake/build/blueprint/`.
- Does not produce the final PDF or HTML by itself.

When to use it:

- After changing `@[blueprint]` declarations.
- After adding or removing Lean files that should appear in the file-list-first blueprint.
- For faster iteration on one module, when you only need extraction refreshed.

### `./scripts/blueprint.sh pdf`

Build the PDF blueprint:

```sh
./scripts/blueprint.sh pdf
```

What it does:

- Regenerates `blueprint/src/content.tex`.
- Deletes previous PDF build products under `blueprint/print/`.
- Runs `leanblueprint pdf`.
- Produces:

  ```text
  blueprint/print/print.pdf
  ```

When to use it:

- When you want the printable blueprint.
- When you are checking heading layout, theorem order, or statement rendering.

### `./scripts/blueprint.sh web`

Build the HTML blueprint:

```sh
./scripts/blueprint.sh web
```

What it does:

- Regenerates `blueprint/src/content.tex`.
- Deletes previous HTML build products under `blueprint/web/` and `blueprint/src/web.paux`.
- Runs `leanblueprint web`.
- Produces:

  ```text
  blueprint/web/index.html
  ```

When to use it:

- When you want the web blueprint.
- When you are checking the file-list-first hierarchy in HTML.

### `./scripts/blueprint.sh checkdecls`

Validate declarations mentioned in the generated blueprint declaration list:

```sh
./scripts/blueprint.sh checkdecls
```

What it does:

- Regenerates `blueprint/src/content.tex`.
- Runs:

  ```sh
  lake exe checkdecls blueprint/lean_decls
  ```

- Verifies that every declaration listed in `blueprint/lean_decls` exists in the project environment.

Important note:

- `blueprint/lean_decls` is produced by the blueprint document build flow.
- If you want the check to reflect the latest rendered blueprint, run `web` first or just run `all`.

### `./scripts/blueprint.sh all`

Run the full pipeline:

```sh
./scripts/blueprint.sh all
```

What it does, in order:

1. Regenerates `blueprint/src/content.tex`.
2. Cleans previous PDF output.
3. Cleans previous HTML output.
4. Runs `lake build :blueprint`.
5. Runs `leanblueprint pdf`.
6. Runs `leanblueprint web`.
7. Runs `lake exe checkdecls blueprint/lean_decls`.

This is the safest command when you want everything refreshed consistently.

## Helper Commands

### `./scripts/with_blueprint_env.sh <command...>`

Run any command inside the repo-local blueprint environment:

```sh
./scripts/with_blueprint_env.sh gs --version
./scripts/with_blueprint_env.sh dot -V
./scripts/with_blueprint_env.sh xelatex --version
```

What it does:

- Prepends repo-local tool locations to `PATH`.
- Adds local shared libraries to `LD_LIBRARY_PATH` when needed.
- Exposes:
  - `.venv/bin`
  - `scripts/bin`
  - local Graphviz
  - local Ghostscript
  - local MuPDF
  - local TinyTeX

Use this when you want to call tooling directly instead of going through `blueprint.sh`.

### `./scripts/generate_blueprint_content.py`

Generate the file-list-first blueprint structure:

```sh
./scripts/with_blueprint_env.sh ./.venv/bin/python scripts/generate_blueprint_content.py
```

Normally you do not need to run this manually because `blueprint.sh` runs it for you.

What it does:

- Reads the first `[[lean_lib]]` entry from `lakefile.toml`.
- Walks the Lean files under that root library directory.
- Uses file and folder names for headings.
- Does not use the root library name as a heading.
- Rewrites:

  ```text
  blueprint/src/content.tex
  ```

Hierarchy mapping:

- `OpenCLean.Solution` -> section `Solution`
- `OpenCLean.Folder.SubFolder.Second` -> section `Folder`, subsection `SubFolder`, subsubsection `Second`
- deeper paths continue with `paragraph`, `subparagraph`, then a custom numbered fallback heading

## Direct Commands Behind The Wrapper

These are the underlying commands used by the wrapper.

Normal Lean build of one module:

```sh
lake build OpenCLean.Solution
```

Blueprint build of one module:

```sh
lake build OpenCLean.Solution:blueprint
```

Full blueprint extraction build:

```sh
lake build :blueprint
```

Direct PDF build:

```sh
./scripts/with_blueprint_env.sh ./.venv/bin/leanblueprint pdf
```

Direct HTML build:

```sh
./scripts/with_blueprint_env.sh ./.venv/bin/leanblueprint web
```

Direct declaration check:

```sh
./scripts/with_blueprint_env.sh lake exe checkdecls blueprint/lean_decls
```

## Outputs

Main generated outputs:

- `blueprint/src/content.tex`
- `.lake/build/blueprint/`
- `blueprint/print/print.pdf`
- `blueprint/web/index.html`
- `blueprint/lean_decls`

## Common Mistakes

- Passing a filename instead of a module name:

  ```sh
  ./scripts/blueprint.sh build OpenCLean/Solution.lean
  ```

  This is wrong. Use:

  ```sh
  ./scripts/blueprint.sh build OpenCLean.Solution
  ```

- Running `checkdecls` alone and expecting it to reflect a blueprint document you have not rendered yet.

- Editing `blueprint/src/content.tex` by hand.
  It is generated and will be overwritten.

## Recommended Workflow

Fast iteration on one Lean module:

```sh
lake build OpenCLean.Solution
./scripts/blueprint.sh build OpenCLean.Solution
./scripts/blueprint.sh pdf
```

Full refresh before review:

```sh
./scripts/blueprint.sh all
```
