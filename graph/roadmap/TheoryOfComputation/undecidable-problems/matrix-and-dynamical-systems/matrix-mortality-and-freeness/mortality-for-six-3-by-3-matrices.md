# Mortality is undecidable for six 3 × 3 integer matrices

Given a set $E$ of exactly six $3\times 3$ integer matrices, no algorithm decides whether some nonempty product of matrices from $E$ is the zero matrix. The factors may repeat, and their order matters. The number of generators and the dimension are fixed; the entries are the input.

## Proof sketch

Neary constructs five pairs of binary words from a simulated computation. Their concatenations match along some nonempty sequence of indices if and only if the simulated tag system halts on its prescribed input. Thus matching is undecidable on the very family to which Neary applies the reduction of Halava and Harju. This gives the six-matrix bound, improving the [earlier bound of seven matrices in dimension three](mortality-and-freeness-bounds-from-claus.md) obtained from a seven-pair correspondence problem.

## Depends on

- [The matrix mortality problem](the-matrix-mortality-problem.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Matching is undecidable on Neary's five-pair family](neary-five-pair-matching.md)
- [From five word pairs to mortality tests in dimension three](five-pair-mortality-reduction.md)

## See also

- [Mortality is undecidable for two 18 × 18 integer matrices](mortality-for-two-18-by-18-matrices.md), the second part of Neary's Corollary 12.

## Sources

- T. Neary, [“Undecidability in Binary Tag Systems and the Post Correspondence Problem for Five Pairs of Words”](https://doi.org/10.4230/LIPIcs.STACS.2015.649), *STACS 2015*, LIPIcs 30, pp. 649–661: §1, p. 650 (mortality and the earlier bounds); §4, Definition 10 and Theorem 11, p. 659, and Corollary 12 with the preceding sentence, p. 660.
