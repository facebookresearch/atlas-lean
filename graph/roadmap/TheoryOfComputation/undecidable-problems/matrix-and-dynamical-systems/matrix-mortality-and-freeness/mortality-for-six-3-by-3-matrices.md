# Mortality is undecidable for six 3 × 3 integer matrices

Given a set $E$ of exactly six $3\times 3$ integer matrices, no algorithm decides whether some nonempty product of matrices from $E$ is the zero matrix. The factors may repeat, and their order matters. The number of generators and the dimension are fixed; the entries are the input.

## Proof sketch

Neary starts with a set of five pairs of binary words for which one must decide whether a nonempty sequence of pairs gives equal concatenations. Applying the reduction of Halava and Harju to the instances in Neary's Theorem 11 gives the six-matrix bound. This improves the [earlier bound of seven matrices in dimension three](mortality-and-freeness-bounds-from-claus.md), obtained from a seven-pair correspondence problem.

## Depends on

- [The matrix mortality problem](the-matrix-mortality-problem.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable for five pairs of words](../../post-correspondence-problem/the-post-correspondence-problem-is-undecidable-f.md)
- [From five word pairs to mortality tests in dimension three](five-pair-mortality-reduction.md)

## See also

- [Mortality is undecidable for two 18 × 18 integer matrices](mortality-for-two-18-by-18-matrices.md), the second part of Neary's Corollary 12.

## Sources

- T. Neary, [“Undecidability in Binary Tag Systems and the Post Correspondence Problem for Five Pairs of Words”](https://doi.org/10.4230/LIPIcs.STACS.2015.649), *STACS 2015*, LIPIcs 30, pp. 649–661: §1, p. 650 (mortality and the earlier bounds); §4, Definition 10 and Theorem 11, p. 659, and Corollary 12 with the preceding sentence, p. 660.
