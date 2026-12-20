# Domino hardness on every nonempty rhombus subshift

For every nonempty subshift $X$ of edge-to-edge plane tilings by translates of finitely many rhombus shapes, the domino problem on $X$ is $\Pi^0_1$-hard under computable many-one reductions, hence undecidable. The shapeset and $X$ are fixed; the input is a finite colored tileset on those shapes. No effectivity hypothesis on $X$ is needed. The Penrose rhombus subshift is one example.

## Depends on

- [The domino problem on a rhombus subshift](domino-problem-on-a-rhombus-subshift.md)
- [The arithmetical class $\Pi_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The classical domino problem is co-computably enumerable-complete](classical-domino-problem-is-co-re-complete.md)
- [A recurrent shape after restricting a subshift](a-recurrent-shape-after-restriction.md)
- [Wang coding on a selected recurrent shape](wang-coding-on-a-recurrent-rhombus.md)
- [Lifting a domino instance from a shape restriction](domino-reduction-from-a-shape-restriction.md)
- [Halting is undecidable](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Expansion

First restrict the shapeset so that the remaining subshift is nonempty and one shape recurs uniformly in every tiling. Use the recurrent-shape coding from the proof of [Proposition 22](shape-recurrent-domino-hardness.md) there, then lift the instance to the original shapeset with fresh edge colors. The choice of the restriction need not be computable from $X$; only the map for that fixed choice must be computable.

## Sources

- B. Hellouin de Menibus, V. H. Lutfalla and C. Noûs, [“The Domino Problem Is Undecidable on Every Rhombus Subshift”](https://doi.org/10.1007/978-3-031-33264-7_9), DLT 2023, LNCS 13911, pp. 100–112; abstract, §2.3 (hardness implies undecidability), §3.3, Theorem 26 with its proof and Remarks 27–29 of [arXiv:2302.12086v1](https://arxiv.org/abs/2302.12086v1).
