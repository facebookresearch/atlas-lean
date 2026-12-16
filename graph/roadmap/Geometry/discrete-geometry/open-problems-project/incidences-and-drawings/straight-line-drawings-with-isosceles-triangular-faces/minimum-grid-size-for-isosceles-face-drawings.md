# How large a grid is needed for integer-coordinate isosceles-face drawings?

Fix a finite plane graph $G$ whose bounded faces are triangles and that admits a straight-line isosceles-face drawing with integer coordinates and crossings allowed. The grid size for this input is the least nonnegative integer $N$ for which such a drawing places every vertex in $\{0,\ldots,N\}^2$.

How large can this minimum be over inputs with $n$ vertices that admit an integer-coordinate drawing? The drawing may depend on $G$, but the sought worst-case bound depends only on $n$. In this convention $N$ is the side length, not the number of lattice points.

## Depends on

- [Isosceles drawings when crossings are allowed](existence-of-crossing-allowed-isosceles-face-drawings.md), for distinct vertex positions and nondegenerate isosceles triangles on the designated facial triples.
- The square integer grid $\{0,\ldots,N\}^2$.

## Proof depends on

This asks for a bound on the minimum grid size among integer-feasible inputs. It does not assume that an integer drawing exists whenever a real one does.

## Remarks

The [integer-coordinate feasibility question](integer-coordinate-isosceles-face-realization.md) asks whether an integer drawing exists at all for an input known to admit a real drawing. Here, the minimization is over placements of one fixed input, and the worst case is taken over inputs only after that minimization.

## Sources

- [The Open Problems Project, problem 69](https://topp.openproblem.net/p69), Statement, the question about the grid size needed when such drawings exist.
