# The domino problem on every FLC tiling set is $\Pi^0_1$-hard

Fix a finite shapeset $\mathcal S$ and a nonempty set $X$ of $\mathcal S$-tilings with finite local complexity. The shapeset
and $X$ are fixed. Inputs use the [fixed bounded-pattern numbering](geometric-tilings-and-the-domino-problem-on-a-se.md) for $X$: an underlying geometric pattern is named by its number, and the input adds only a finite alphabet and finite labels. Thus an input to the domino problem on $X$ is finite data consisting of a symbolic-geometric tileset over $\mathcal S$ and finitely many forbidden labeled patterns.

**Theorem.** The domino problem on $X$ is $\Pi^0_1$-hard under computable many-one reductions, and therefore undecidable.

This includes the classical domino problem when $X$ is the set of edge-to-edge tilings by a unit square, and [the corresponding earlier theorem for subshifts of rhombus tilings](rhombus-subshift-domino-complexity.md). The conclusion is hardness, not membership in $\Pi^0_1$: the tilings in an arbitrary fixed set $X$ can be arbitrarily complex.

## Depends on

- [Geometric tilings and the domino problem on a set of tilings](geometric-tilings-and-the-domino-problem-on-a-se.md)
- [The arithmetical class $\Pi_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The classical domino problem is $\Pi^0_1$-complete](classical-domino-problem-is-pi-one-complete.md)
- [The nearest-neighbor domino problem reduces to the domino problem on an FLC tiling set](nearest-neighbor-domino-problem-reduces-to-flc-domino.md)
- [Halting is undecidable](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- B. Hellouin de Menibus, V. H. Lutfalla and P. Vanier, "Decision problems on geometric tilings", *Theoretical Computer Science* 1067, article 115756, 2026, doi:10.1016/j.tcs.2026.115756; read in arXiv:2409.11739v2: Theorem 13, its proof in Sections 3.1–3.3, and Remark 17, with the numbering of that version.
