# Completely positive maps and Hilbert sums

These APIs construct completely positive maps from finite Gram inequalities and form Hilbert
sums of unital completely positive maps. They use canonical C-star norms and orders, arbitrary
family indices, and all finite matrix sizes. Nonunital and zero coefficient algebras are allowed
for the Gram inverse; empty families and zero Hilbert fibres are allowed for the sum.

The six direct MathlibExt implementations retain their original authors and mathematical scope. Their
exact original texts are entries of [source-originals.jsonl](source-originals.jsonl), keyed by
full Lean paths. [source-records.json](source-records.json) records original and current hashes,
entry pointers, adaptations, and Lean/Mathlib pins. The current Main FiniteGram, Canonical,
Bounded, and Basic modules are prerequisites and are reused without replacement.

The importing client derives the doubling map from its Gram inequalities, checks a nonreal two-
by-two positive matrix, and exercises a Hilbert sum indexed by all natural numbers. It checks
two nonreal packet coordinates, the other coordinates, and a sharp operator norm, with zero-map
and empty-family cases.
