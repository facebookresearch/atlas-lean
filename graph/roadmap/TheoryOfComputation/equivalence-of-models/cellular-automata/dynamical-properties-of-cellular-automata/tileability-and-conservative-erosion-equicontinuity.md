# Tileability and equicontinuity for the conservative-erosion automaton

Let $\tau$ be a finite planar tile set, and consider the [conservative-erosion automaton $G_\tau$](conservative-erosion-automaton.md) on its full two-dimensional configuration space. If $\tau$ does not tile the plane, then $G_\tau$ is sensitive to initial conditions. If $\tau$ tiles the plane, then $G_\tau$ has equicontinuous points. In the latter case, every equicontinuous point consists wholly of solid states, contains exactly one occurrence of the arrow-coordinate marker $\bot$, and has a valid $\tau$-tiling as its tile coordinate.

## Depends on

- [The conservative-erosion automaton of a tile set](conservative-erosion-automaton.md)
- [Sensitivity and equicontinuity of cellular automata](sensitivity-and-equicontinuity-of-cellular-automata.md)
- [Wang tiles and valid tilings](../../../undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)

## Proof depends on

- [Conservative erosion preserves the core of a valid square obstacle](conservative-erosion-protects-obstacle-core.md)

## Expansion

State the shape and separation of the finite valid obstacles (Lemma 4), eventual erosion into the obstacle subshift (Lemma 5(1)), and the particle infiltration property for that subshift (Section 4.2's adaptation of Lemma 3). Distinguish protection of a central core from the separate infiltration argument that rules out liquid points and missing or repeated center markers.

## Sources

- M. Sablik and G. Theyssier, "Topological Dynamics of Cellular Automata: Dimension Matters", *Theory of Computing Systems* 48 (2011), 693–714, [doi:10.1007/s00224-010-9255-x](https://doi.org/10.1007/s00224-010-9255-x), §4.2, Proposition 5 and its proof, including Lemmas 4–5 and the use of Lemma 3; also [arXiv:0811.2731v2](https://arxiv.org/abs/0811.2731v2).
