# The conservative-erosion automaton detects tileability

Let $\tau$ be a finite set of Wang tiles and let $G_\tau$ be its [conservative-erosion cellular automaton](conservative-erosion-cellular-automaton.md).

1. If $\tau$ does not tile the plane, then $G_\tau$ is sensitive to initial conditions.
2. If $\tau$ tiles the plane, then $G_\tau$ has equicontinuous points.
3. Every equicontinuous point of $G_\tau$ consists entirely of solid states, has exactly one occurrence of the central marker $\bot$, and its $\tau$-component is a valid tiling of the plane.

Consequently, $G_\tau$ is sensitive exactly when $\tau$ does not tile the plane, and it has an equicontinuous point exactly when $\tau$ does tile the plane.

## Proof sketch

If $\tau$ does not tile the plane, compactness gives a square size for which no valid tiling exists. Conservative erosion eventually exposes liquid near the center, after which the source's particle-infiltration argument gives one sensitivity constant for every initial configuration. If $\tau$ tiles the plane, nested valid square obstacles centered at one $\bot$ protect larger and larger central regions forever, producing an equicontinuous point. Conversely, erosion and infiltration rule out liquid, an invalid tiling, zero occurrences of $\bot$, or two occurrences of $\bot$ in any equicontinuous point.

## Depends on

- [Sensitivity and equicontinuity of cellular automata](sensitivity-and-equicontinuity-of-cellular-automata.md)
- [Wang tiles and valid tilings](../../../undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)

## Proof depends on

- [The conservative-erosion cellular automaton $G_\tau$](conservative-erosion-cellular-automaton.md)

## Sources

- M. Sablik and G. Theyssier, "Topological dynamics of cellular automata: dimension matters", *Theory of Computing Systems* 48(3):693–714, 2011 (published online 2010), doi:10.1007/s00224-010-9255-x; read in arXiv:0811.2731v2: Proposition 5 and its proof, using Lemmas 4 and 5 and the infiltration lemma from Section 4.1.
