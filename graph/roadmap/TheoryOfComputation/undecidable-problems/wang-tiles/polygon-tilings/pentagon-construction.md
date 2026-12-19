# Encoding the zero test in a pentagon

Demaine and Langerman start with a generic quadrilateral and glue a very flat isosceles triangle to one edge. For the input number $r\in[0,1]$, the apex angle is $180^\circ-r/100$. The case $r=0$ in their construction is the degenerate triangle, a line segment.

The geometric part to expand is the choice of the quadrilateral and the tileability distinction between the degenerate and nondegenerate cases.

## Depends on

- [Tiling by polygonal prototiles](tiling-by-polygonal-prototiles.md)
- [Computable polygon input](computable-polygon-input.md)

## Proof depends on

None.

## Sources

- Erik D. Demaine and Stefan Langerman, [“Tiling with Three Polygons Is Undecidable”](https://doi.org/10.4230/LIPIcs.SoCG.2025.39), *SoCG 2025*, LIPIcs 332, article 39, §4.1, proof of Theorem 4.3, pp. 39:11–12.
