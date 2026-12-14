# Third-party notices

The ATLAS website is part of [atlas-lean](https://github.com/facebookresearch/atlas-lean), released under the
[Apache License 2.0](https://github.com/facebookresearch/atlas-lean/blob/main/LICENSE). It includes, or is built from,
the following works of others, each under its own licence. atlas-lean's own attribution notices are in its
[NOTICE](https://github.com/facebookresearch/atlas-lean/blob/main/NOTICE) file.

## Font

**Montserrat**, the variable font, from the npm package `@fontsource-variable/montserrat` 5.3.1.
Copyright 2011 The Montserrat Project Authors (https://github.com/JulietaUla/Montserrat).
Licensed under the SIL Open Font License, Version 1.1: [licence text](static/licenses/montserrat-OFL-1.1.txt).

## Mathematics typesetting

**KaTeX** 0.16.38 and its fonts. Copyright (c) 2013-2020 Khan Academy and other contributors.
Licensed under the MIT License: [licence text](static/licenses/katex-MIT.txt).

## Search index

The search index holds the names, statements, documentation strings, files and lines of the Lean declarations of the
following libraries, at the versions its manifest (`static/search/manifest.json`) records. Each is licensed under the
[Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0); each source file names its copyright holders.

- **Mathlib** (https://github.com/leanprover-community/mathlib4). Copyright the Mathlib authors and contributors.
- **Lean 4 core**, `Init` and `Std` (https://github.com/leanprover/lean4). Copyright Microsoft Corporation, Lean FRO,
  LLC, and the Lean contributors.
- **Batteries** (https://github.com/leanprover-community/batteries). Copyright the Batteries authors and contributors.

## Query embedding

**blink-8M** by Minish (https://huggingface.co/minishlab/blink-8M, revision
`ba7762055430a762ddaa820f27ce1595a8832783`), a static text-embedding model, licensed under the MIT License. The site
ships a reduced table of its token vectors and its WordPiece vocabulary (`static/search-preview/`), which the
open-problems search uses to match by meaning.

## Map

The Graph page's map (`src/components/GraphMap/`) is modified from the project map of atlas-lean
(`autoform/autoform_cli/ui/assets/` at commit `190c90124f62a136e168eee6df7cbfa84f2cb035`). Copyright (c) Meta
Platforms, Inc. and affiliates. Licensed under the Apache License 2.0; `src/components/GraphMap/README.md` lists the
changes.

## JavaScript libraries

The site's scripts bundle open-source libraries, among them React, Docusaurus, react-markdown and the unified, remark
and rehype packages, under the MIT License and other permissive licences. Their notices are kept in the
`*.LICENSE.txt` files next to the scripts in the built site.
