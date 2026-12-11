# Coordinate test for an isosceles-face drawing

Fix an input embedding whose bounded faces are triangles. A designated triple is the vertex triple of a bounded face. Place each vertex $v$ at $p_v=(x_v,y_v)\in\mathbb R^2$. For vertices $u,v$, write $D_{uv}=\lVert p_u-p_v\rVert_2^2$. In the crossing-allowed model, the placement is valid when these conditions hold:

1. For every pair of distinct vertices, $D_{uv}>0$, including pairs that do not form an edge.
2. For every designated triple $(u,v,w)$, $\det(p_v-p_u,p_w-p_u)\ne0$, so the triangle is nondegenerate.
3. For that same triple, at least one of $D_{uv}=D_{uw}$, $D_{uv}=D_{vw}$, or $D_{uw}=D_{vw}$ holds. Equilateral triangles satisfy this test.

The test does not constrain segment crossings or create new triples from them.

## Depends on

- [Isosceles drawings when crossings are allowed](isosceles-face-realization-with-crossings.md): the input embedding gives the designated triples and the output drawing need not be planar.

## Sources

- [The Open Problems Project, problem 69](https://topp.openproblem.net/p69), Statement, for the isosceles condition and the variant allowing crossings.
- J. R. Shewchuk, [*Robust Adaptive Floating-Point Geometric Predicates*](https://people.eecs.berkeley.edu/~jrs/papers/robust-predicates.pdf), Proceedings of the 12th Annual Symposium on Computational Geometry (1996), §5.1, “Orientation and Incircle,” for the orientation determinant and its collinearity test. Only the determinant criterion is used here, not its floating-point implementation.
