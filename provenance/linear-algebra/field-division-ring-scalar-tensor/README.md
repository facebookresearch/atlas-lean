# Field, division-ring and tensor source custody

`files.jsonl` binds nine installed MathlibExt modules to their original sources
and unchanged current exports. `source/manifest.txt` indexes nine selected
original records in `source/source-originals.txt`. Each record retains its literal
UTF-8 source text, original SHA-256, authors and JSON escaping.

The modules are copied unchanged from the existing operator-measure-linear
contribution. Their differences from the archived originals are the repository
copyright/license header, mathematical documentation and whitespace. All
non-comment Lean tokens, public types and proof bodies are preserved. Historical
export ledgers are identified by the public commit links in the rows.

`consumer-files.jsonl` records a new public-API consumer for the real-to-complex
finite-Galois tensor equivalence. It distinguishes the identity and conjugation
coordinates, which tensor factor is conjugated, and the self-extension boundary.
This consumer does not establish coverage of every module in the theme.
Validation results belong to the pull request and its CI checks.
