# The classical domino problem is co-computably enumerable-complete

Given a finite set of square Wang tiles, ask whether copies placed on $\mathbb Z^2$ without rotation or reflection can match along every common edge. The set of yes-instances is $\Pi^0_1$-complete under computable many-one reductions: it is co-computably enumerable, and every co-computably enumerable problem reduces to it.

## Depends on

- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [The arithmetical class $\Pi_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Compactness criterion for Wang tilings](../exists-valid-iff-squares.md)
- [Coding nonhalting by plane Wang tilings](nonhalting-coded-by-wang-tilings.md)
- [Recognizability and many-one reduction to the halting set](../../../degrees-and-hierarchies/completeness-of-the-halting-set/re-pred-iff-many-one-reducible-halting-s.md)

## Expansion

The compactness criterion for square Wang tiles gives the upper bound by finite tests. For hardness one uses a computation encoded so that a plane tiling exists in the nonhalting case. This is the completeness result, not just the undecidability of plane tileability.

## Sources

- B. Hellouin de Menibus, V. H. Lutfalla and C. Noûs, [“The Domino Problem Is Undecidable on Every Rhombus Subshift”](https://doi.org/10.1007/978-3-031-33264-7_9), DLT 2023, LNCS 13911, pp. 100–112; §2.3, Definitions 9–11, and §2.4, Theorem 13 (Berger) of [arXiv:2302.12086v1](https://arxiv.org/abs/2302.12086v1).
- B. Durand, A. Romashchenko and A. Shen, [“Fixed-point tile sets and their applications”](https://doi.org/10.1016/j.jcss.2011.11.001), *Journal of Computer and System Sciences* 78 (2012), 731–764; §5, “Variable zoom factor,” the domino-problem construction just before Theorem 5 in [arXiv:0910.2415v7](https://arxiv.org/abs/0910.2415v7).
- R. Berger, *The Undecidability of the Domino Problem*, Memoirs of the American Mathematical Society 66 (1966); credited in Theorem 13 above.
