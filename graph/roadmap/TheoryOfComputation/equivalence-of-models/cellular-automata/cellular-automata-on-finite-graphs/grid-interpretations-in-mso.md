# Interpreting grids and tilings in bounded-degree MSO

The grid encodings in Lemma 15 use vertex-set quantification on a graph of bounded degree. The degree bound permits the encoding of edge sets by vertex sets, so the grid can be interpreted as a minor, not just as a subgraph. The finite-grid and infinite-grid encodings must each keep a fixed quantifier prefix signature as the tile constraints vary.

## Depends on

- [Monadic second-order logic on labeled graphs](mso-on-labeled-graphs.md)
- [Quantifier prefix signature of a prenex MSO formula](mso-quantifier-prefix-signature.md)
- [Finite and infinite grid minors in bounded-degree graphs](grid-minors-for-mso.md)
- [The quadrant tiling problem](../../../undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)

## Proof depends on

None.

## Expansion

Separate the bounded-degree encoding of edge sets, the interpretation of grid minors and the control of the two prefix signatures.

## Sources

- Guillaume Theyssier, [*FO Logic on Cellular Automata Orbits Equals MSO Logic*](https://doi.org/10.4230/LIPIcs.ICALP.2024.154), ICALP 2024, LIPIcs 297, article 154, §4, introduction to Lemma 15 and Lemma 15, p. 154:15 (citing Courcelle [16] for edge sets).
