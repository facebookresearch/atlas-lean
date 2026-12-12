# Lifting a domino instance from a shape restriction

Fix a rhombus subshift $X$ on a finite shapeset $S$ and a subset $S'\subseteq S$. There is a computable many-one reduction from the domino problem on $\rho_{S'}(X)$ to the domino problem on $X$. It sends a tileset on $S'$ to a tileset on $S$ that has a color-matching tiling over $X$ exactly when the input has one over $\rho_{S'}(X)$.

## Depends on

- [The domino problem on a rhombus subshift](domino-problem-on-a-rhombus-subshift.md)
- [Restriction to a rhombus shapeset](restriction-to-a-rhombus-shapeset.md)
- [Mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

None.

## Expansion

Keep all the input tiles. For each omitted shape add one tile, using a different fresh color for each added edge. No added tile can have a matching neighbor across its edge, so none occurs in a plane tiling. The added tiles supply a representative for each shape, as the definition of tileset requires. The map uses the fixed subset $S'$, not an algorithm for finding one from $X$.

## Sources

- B. Hellouin de Menibus, V. H. Lutfalla and C. Noûs, [“The Domino Problem Is Undecidable on Every Rhombus Subshift”](https://doi.org/10.1007/978-3-031-33264-7_9), DLT 2023, LNCS 13911, pp. 100–112; §3.3, the map in the proof of Theorem 26, Figure 13 and Remark 27 of [arXiv:2302.12086v1](https://arxiv.org/abs/2302.12086v1).
