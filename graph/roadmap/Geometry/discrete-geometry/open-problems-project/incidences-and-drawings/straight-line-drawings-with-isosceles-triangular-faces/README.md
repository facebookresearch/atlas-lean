# Straight-line drawings with isosceles triangular faces (TOPP 69)

[TOPP 69](https://topp.openproblem.net/p69) asks for straight-line drawings of interior-triangulated plane graphs in which the designated triangular faces are isosceles. Keeping the drawing crossing-free and allowing crossings give different questions.

- [Crossing-allowed isosceles-face drawing](crossing-allowed-isosceles-face-drawing.md)
- [Isosceles drawings when crossings are allowed](existence-of-crossing-allowed-isosceles-face-drawings.md)
- [Does an isosceles-face drawing have an integer-coordinate realization?](integer-coordinate-isosceles-face-realization.md)
- [How large a grid is needed for integer-coordinate isosceles-face drawings?](minimum-grid-size-for-isosceles-face-drawings.md)
- [Recognizing feasible isosceles-face drawings](recognizing-isosceles-face-drawings.md)
- [Triangulations with no crossing-free isosceles drawing](triangulations-with-no-crossing-free-isosceles-drawing.md)

The triangular triples belong to the input embedding. Intersections of new segments do not create new triples to check. Frati's [crossing-free obstruction](https://doi.org/10.1016/j.ipl.2010.04.001) does not rule out a drawing of the same graph when crossings are allowed. The grid question further restricts the coordinates, so the existence of a real drawing does not by itself supply an integer-grid witness.

## What a feasibility test has to check

Write $p_v=(x_v,y_v)$ for each vertex and $D_{uv}=\|p_u-p_v\|_2^2$ for squared distance. For the crossing-allowed real-coordinate question, a coordinate description checks the following:

1. For every pair of distinct vertices, $D_{uv}>0$, including pairs that do not form an edge.
2. For every designated triple $(u,v,w)$, the determinant of $p_v-p_u$ and $p_w-p_u$ is nonzero, so that the triangle is nondegenerate.
3. For that same triple, at least one of $D_{uv}=D_{uw}$, $D_{uv}=D_{vw}$ or $D_{uw}=D_{vw}$ holds. All three may hold; equilateral triangles are allowed.

These checks do not constrain intersections of segments. They specify the feasibility question; they do not say that a placement always exists, determine its recognition complexity, or give a grid bound.
