# Testing a computable number for zero

Determining whether a computable real number is zero is co-RE-complete. For the hardness direction, Demaine and Langerman associate to a Turing machine $T$ a computable number $a_T$ whose $n$th bit after the binary point is one if $T$ halts after $n$ steps, and zero otherwise. Then $a_T=0$ if and only if $T$ does not halt.

## Depends on

- [Machine representation of a computable real number](computable-real-input.md)
- [Halting set](../../../degrees-and-hierarchies/turing-reducibility/halting-set.md)
- [Co-recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Every recognizable predicate many-one reduces to the halting set](../../../degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)

## Sources

- Erik D. Demaine and Stefan Langerman, [“Tiling with Three Polygons Is Undecidable”](https://doi.org/10.4230/LIPIcs.SoCG.2025.39), *SoCG 2025*, LIPIcs 332, article 39, §4.1, the paragraph immediately before Theorem 4.3, p. 39:11.
