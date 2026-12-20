# Coding nonhalting by plane Wang tilings

From a Turing machine $M$ one can effectively construct a finite set of square Wang tiles that admits a matching tiling of the whole plane if and only if $M$ does not halt on the empty input word $\varepsilon$: the simulated computation starts on an empty tape.

## Depends on

- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [Mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Halting of a machine on an input word](../../../equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/tm2-halts-on.md)

## Proof depends on

None.

## Expansion

Durand, Romashchenko and Shen use nested macrotiles with increasing zoom factors. Each level simulates the same computation on the empty tape for an increasing amount of time. Halting prevents a tiling at a sufficiently high level; otherwise the simulation is compatible with the hierarchical tilings. The further expansion is the variable-zoom construction and its consistency checks in §5.

## Sources

- B. Durand, A. Romashchenko and A. Shen, [“Fixed-point tile sets and their applications”](https://doi.org/10.1016/j.jcss.2011.11.001), *Journal of Computer and System Sciences* 78 (2012), 731–764; §5, “Variable zoom factor,” the domino-problem construction just before Theorem 5 in [arXiv:0910.2415v7](https://arxiv.org/abs/0910.2415v7).
