# Irreducibility of a block anti-diagonal nonnegative matrix

Let `m` and `n` be finite index
sets, and let `L` be an `m × n` and `M` an `n × m` matrix with nonnegative entries in a linearly
ordered ring such as `ℝ`. Then the matrix `[[0, L], [M, 0]]` on `m ⊕ n` is irreducible iff the
products `L M` and `M L` are irreducible and every row of `L` and every row of `M` has a positive
entry. Irreducibility is Mathlib's `Matrix.IsIrreducible`: nonnegative entries and, for all
indices `i, j` (`i = j` included), a path of positive length from `i` to `j` along positive
entries.

## Sources

- A. Iggidr, G. Sallet and M. O. Souza, *On the dynamics of a class of multi-group models for vector-borne diseases*, arXiv:1409.1470 (2014), Proposition 2.1, for square real `L` and `M`, with the condition on the rows stated as `L v` and `M v` entrywise positive for some, and hence every, entrywise positive vector `v`; the rectangular case is not stated there.
