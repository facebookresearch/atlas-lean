# The Monge point of a simplex

Let $p_0,\ldots,p_n$ be the affinely independent vertices of an $n$-simplex in a real inner product affine space with its norm distance. Write $O$ for the circumcentre (the point in the affine span equidistant from the vertices) and $G$ for the centroid (their average with equal weights). For $n\ge2$ the Monge point $M$ is specified by

$$
M-O=\frac{n+1}{n-1}(G-O).
$$

For $n=0$ or $n=1$, $M=O$: in the defining ratio the natural-number subtraction stops at zero and division by zero gives zero.

Source: Mathlib, [Affine.Simplex.mongePoint](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/MongePoint.lean#L74 "Affine.Simplex.mongePoint").
