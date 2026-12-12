# Positive entries of the powers of a nonnegative matrix

Let `M` be an entrywise
nonnegative square matrix over a finite index type `ι`, with entries in a linearly ordered ring
`R`, and let `i j : ι`. Some power `M ^ n` has a positive `(i, j)` entry iff `j` is reached from
`i` along positive entries of `M`:
`(∃ n, 0 < (M ^ n) i j) ↔ Relation.ReflTransGen (fun a b => 0 < M a b) i j`.

## Sources

- the proof is adapted from the private lemma `exists_pow_pos_iff_reflTransGen` of `Domains/Biology/Transcriptomics/VelocityTransitionMatrix.lean`, stated there for real matrices, which this lemma replaces. Mathlib's `Matrix.pow_apply_pos_iff_nonempty_path` is the corresponding statement for each fixed `n`, with the paths of length `n` in `Matrix.toQuiver M`.
