# PhyslibExt

Reusable, fully proved physics that extends
[Physlib](https://github.com/leanprover-community/physlib). Besides the Physlib
conventions in [Coding style](../../docs/contributing/code-style.md#coding-style):

- mirror Physlib's folders (`StatisticalMechanics/`, `CondensedMatter/`, ...);
- reuse Physlib's definitions, and connect any parallel one to Physlib's with a
  proved bridge lemma;
- open each module's documentation with `# Title`, a one-line summary,
  `## i. Overview`, `## ii. Key results`, `## iii. Table of contents` and
  `## iv. References`, then number its sections `## A. ...`;
- give each `theorem`, like each definition, a docstring.

Tests and diagnostics go in [`PhyslibExtTest`](../tests/PhyslibExtTest/README.md).
[Library roles](../../docs/contributing/code-style.md#library-roles) says what
belongs in each library and what it may import.
