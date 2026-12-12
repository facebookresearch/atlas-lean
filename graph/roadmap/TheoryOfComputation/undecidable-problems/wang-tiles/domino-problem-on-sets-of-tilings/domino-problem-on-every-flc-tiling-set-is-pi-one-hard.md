# The domino problem on every FLC tiling set is $\Pi^0_1$-hard

Fix a finite shapeset $\mathcal S$ and a nonempty set $X$ of $\mathcal S$-tilings with finite local complexity. The shapeset
and $X$ are fixed. An input to the domino problem on $X$ consists only of a finite alphabet, a finite symbolic-geometric
tileset over $\mathcal S$, and finitely many forbidden patterns.

**Theorem.** The domino problem on $X$ is $\Pi^0_1$-hard under computable many-one reductions, and therefore undecidable.

This includes the classical domino problem, when $X$ is the edge-to-edge tiling by a unit square, and the corresponding
earlier theorem for subshifts of rhombus tilings. The conclusion is hardness, not membership in $\Pi^0_1$: the tilings in
an arbitrary fixed set $X$ can be arbitrarily complex. If the central patterns occurring in $X$ can be enumerated
effectively, the source's Remark 17 strengthens the conclusion to $\Pi^0_1$-completeness.

## Depends on

- [Geometric tilings and the domino problem on a set of tilings](geometric-tilings-and-the-domino-problem-on-a-se.md)
- [The arithmetical class $\Pi_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The classical domino problem is $\Pi^0_1$-complete](classical-domino-problem-is-pi-one-complete.md)
- [The nearest-neighbor domino problem reduces to the domino problem on an FLC tiling set](nearest-neighbor-domino-problem-reduces-to-flc-domino.md)

## Sources

- B. Hellouin de Menibus, V. H. Lutfalla and P. Vanier, "Decision problems on geometric tilings", *Theoretical Computer Science* 1067, article 115756, 2026, doi:10.1016/j.tcs.2026.115756; read in arXiv:2409.11739v2: Theorem 13, its proof in Sections 3.1–3.3, and Remark 17, with the numbering of that version.
