# Eleven polyominoes simulate Wang tilings

For every finite set $\tau$ of Wang tiles, one can effectively construct a set $P(\tau)$ of eleven simply connected polyominoes such that translated copies of $P(\tau)$ tile the plane if and only if $\tau$ tiles the square grid.

One *meat* polyomino encodes all tiles of $\tau$ in diamond-shaped regions. Jaws select one encoded tile, fillers and teeth cover the unused parts of the meat, and wires carry the four selected edge colors to neighboring copies. The translation-only construction forces the selected diamonds and wires into an arrangement that encodes a Wang tiling, while every Wang tiling determines such an arrangement.

## Depends on

- [Generalized Wang tiles](generalized-wang-tiles.md)
- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)

## Proof depends on

None.

## Sources

- Nicolas Ollinger, "Tiling the Plane with a Fixed Number of Polyominoes", in *Language and Automata Theory and Applications (LATA 2009)*, Lecture Notes in Computer Science 5457, pp. 638–647, 2009, doi:[10.1007/978-3-642-00982-2_54](https://doi.org/10.1007/978-3-642-00982-2_54); Section 3 and Theorem 4 in the author manuscript HAL hal-00335781v1.
