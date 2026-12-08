# Field, division-ring and tensor source custody

`files.jsonl` binds five active MathlibExt contributions to their original sources
and current exports. `source/manifest.txt` still indexes all nine original records
in `source/source-originals.txt`. Each original record retains its literal UTF-8
source text, SHA-256, authors and JSON escaping.

`retired-reuse-files.jsonl` preserves the prior export records and records canonical
reuse for the three retired residue modules and the existing Čech module.
The residue comparisons use Mathlib's compatible-scalar maps and equivalence;
naturality and tensor annihilation use the existing general APIs. These routes
include modulus zero, independent scalar and carrier universes, and the original
integer module actions. Čech unit, signed overlap and contraction reuse the Main
provider unchanged; injectivity uses Mathlib's native tensor-unit theorem.
Main's immutable sync records remain unchanged.

The finite-Galois tensor coordinates belong to `Algebra.TensorProduct`.
Their field-extension hypotheses, maps and proof bodies are unchanged apart from
the namespace. Current rows record implementation adaptations truthfully;
original records and historical copied-export fields remain preserved.

`consumer-files.jsonl` records the five consumers of the contributed APIs.
The canonical Čech and residue tests belong to their providers on Main. The
additional nonsymmetric contraction checks with values 20 and 42 remain preserved
in the original consumer at commit `3570e19795d27a5f75ea25156790bfddb57d0055`
for a separate contribution to the canonical tests. The Galois consumer retains
its nonreal coordinate, factor-order and self-extension values under generic names.
The Complex consumer uses the standard real scalar structures. The regular-action
consumers cover the original degree-one cases and a degree-two quaternion example,
including the right-action sign, the constructed basis, and matrix rank.

`graph-identity-custody.jsonl` records historical source-branch identities and
literal annotation rows. It is archive custody, not an active placement or a
request for the graph-sync batch to recreate the retired or reused declarations.
Current page generation and placement belong to that batch. Validation results
belong to the pull request and its CI checks; preparation is not a new compile.
