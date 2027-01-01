# Avoiding monochromatic copies of a fixed triangle

**Question as posed (TOPP 58).** For every triangle $T$ in the plane, is there a coloring of the plane with 3 colors (the coloring may depend on $T$) such that no copy of $T$ obtained by a rigid motion has all three vertices the same color?

The triangle $T$ is chosen first, and the colouring may depend on its shape and size. It is a map $c\colon\mathbb R^2\to\{0,1,2\}$ of the whole plane, without any regularity, and the question asks that for every [rigid motion](../../part-01/platonic-solids-and-regular-polytopes/isom.md) $g$ of the plane the three vertices of $g(T)$ do not all have the same colour.

If all angles of $T$ are at least $30^\circ$, then the answer is yes, by a result of Aichholzer and Perz (2019): one can take a [colouring by parallel strips](strip-colourings-without-monochromatic-copies-of-a-triangle.md).

## Depends on

- [Rigid motions](../../part-01/platonic-solids-and-regular-polytopes/isom.md)

## Proof depends on

The question does not assume an answer.

## Sources

- [The Open Problems Project, problem 58](https://topp.openproblem.net/p58).
- O. Aichholzer and D. Perz, *Triangles in the colored Euclidean plane*, 35th European Workshop on Computational Geometry (EuroCG 2019), extended abstract 10, Section 3, Theorem 3.1, p. 10:6 (not read; unverified), for the case of angles of at least $30^\circ$.
