# Crossing-allowed isosceles-face drawing

Let $G$ be a finite plane graph whose bounded faces have triangular boundaries. A *crossing-allowed isosceles-face drawing* of $G$ places its vertices at distinct points $p_v$ of $\mathbb R^2$ and draws every edge $uv$ as the segment joining $p_u$ and $p_v$. For every triple $u,v,w$ bounding a face of the input other than the unbounded face, the three image points must be noncollinear and at least two of their three pairwise distances must be equal. In particular an equilateral triangle is allowed.

The segments of the new drawing may cross. A crossing is not a new vertex of $G$, and the regions of the new drawing do not supply additional triples to test.

## Depends on

- The plane embedding of the input graph, which specifies its bounded facial triples.
- Collinearity and Euclidean distance in $\mathbb R^2$.

## Expansion

Specify the input plane embedding and its bounded facial triples independently of the placement in the new drawing. The underlying abstract graph alone does not supply those input data.

## Sources

- [The Open Problems Project, problem 69](https://topp.openproblem.net/p69), Statement, for the bounded-face condition and the distinction between allowing crossings and requiring a plane drawing.
- János Pach, [*The Beginnings of Geometric Graph Theory*](https://cs.nyu.edu/~pach/publications/beginnings020713.pdf), §1, for drawing graphs by possibly intersecting straight-line edges.
