# Straight-line drawings with isosceles triangular faces (TOPP 69)

[TOPP 69](https://topp.openproblem.net/p69) asks for straight-line drawings of interior-triangulated plane graphs in which the designated triangular faces are isosceles. Keeping the drawing crossing-free and allowing crossings give different questions.

- [Isosceles drawings when crossings are allowed](isosceles-face-realization-with-crossings.md)
- [Grid size for integer-coordinate isosceles-face drawings](grid-size-for-isosceles-face-drawings.md)
- [Coordinate test for an isosceles-face drawing](coordinate-test-for-isosceles-faces.md)
- [Recognizing feasible isosceles-face drawings](isosceles-face-recognition-complexity.md)
- [Triangulations with no crossing-free isosceles drawing](triangulations-with-no-crossing-free-isosceles-drawing.md)

The triangular triples belong to the input embedding. Intersections of new segments do not create new triples to check. Frati's [crossing-free obstruction](https://doi.org/10.1016/j.ipl.2010.04.001) does not rule out a drawing of the same graph when crossings are allowed. The grid question further restricts the coordinates, so the existence of a real drawing does not by itself supply an integer-grid witness.

The [coordinate test](coordinate-test-for-isosceles-faces.md) describes when a proposed placement is valid. The [recognition question](isosceles-face-recognition-complexity.md) asks whether one exists; neither asks for an integer-grid bound.
