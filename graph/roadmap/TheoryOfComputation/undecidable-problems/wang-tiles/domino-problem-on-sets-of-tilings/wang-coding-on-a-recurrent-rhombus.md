# Wang coding on a selected recurrent shape

For a fixed nonempty rhombus subshift $Y$ and a selected shape $r$ uniformly recurrent in every tiling of $Y$, give the coding step used in the proof of Theorem 26: transform a square Wang instance into a legal colored tileset for $Y$, preserving both yes- and no-instances. The selected shape is fixed before the square tileset is given.

## Depends on

- [The domino problem on a rhombus subshift](domino-problem-on-a-rhombus-subshift.md)
- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [Uniform recurrence of a rhombus shape](uniform-recurrence-of-a-rhombus-shape.md)
- [Mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Square-grid coordinates for a recurrent rhombus](square-grid-of-recurrent-rhombuses.md)

## Expansion

The construction copies the Wang tiles onto $r$. On shapes sharing exactly one edge direction with $r$, link tiles carry the same Wang color on the two edges of that direction and a fresh blank on the other two. Shapes sharing neither direction receive blank on all four edges. The source transports a square tiling onto indexed occurrences of $r$; in the reverse direction, matching along each linker chain makes the colors read off on the square grid match. The expansion must specify the legal output for the entire declared shapeset and input domain under the selected-shape hypothesis.

## Sources

- B. Hellouin de Menibus, V. H. Lutfalla and C. Noûs, [“The Domino Problem Is Undecidable on Every Rhombus Subshift”](https://doi.org/10.1007/978-3-031-33264-7_9), DLT 2023, LNCS 13911, pp. 100–112; §3.2, proof of Proposition 22 and Figures 10–11, and §3.3, proof of Theorem 26 of [arXiv:2302.12086v1](https://arxiv.org/abs/2302.12086v1).
