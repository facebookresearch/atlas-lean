# Square partition localizing a distant electron

Fix $N\ge1$ and $0<C<1/\sqrt N$. There is a smooth square partition $\phi_1,\ldots,\phi_N:\mathbb R^{3N}\to[0,1]$ adapted to the $N$ electron positions:

$$\operatorname{supp}\phi_j\cap\{|x|\ge1\}\subseteq\{x:|x_j|\ge C|x|\}\qquad(1\le j\le N).$$

Here support is the closure of the set on which the function is nonzero. The cutoffs can be chosen constant along each outward ray beyond the unit sphere: $\phi_j(\lambda x)=\phi_j(x)$ for $|x|\ge1$ and $\lambda\ge1$. No coordinate restriction is imposed near $x=0$.

## Depends on

- [Real cutoffs with sum of squares one](real-cutoffs-with-sum-of-squares-one.md)
- [Real $n$-space with the Euclidean norm](../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Closure of a subset](../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)

## Proof depends on

- [Directions with a distant electron](directions-with-a-distant-electron.md)
- [Existence of smooth partitions of unity](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md): on the sphere use the block-coordinate cover; on Euclidean configuration space use the unit ball and the complement of the closed half-unit ball to obtain a $[0,1]$-valued bump supported in the unit ball and equal to one near zero.

## Expansion

Attach the construction in Lemma 11.4, p. 280: extend an angular partition radially, patch each component to one near zero, and divide by the Euclidean length of the resulting nonvanishing vector of cutoffs.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=292), AMS Graduate Studies in Mathematics 157, §11.2, Lemma 11.4, (11.14), p. 279, and the radial extension, interpolation and square normalization in its proof, p. 280; compare the continuous partition in §0.1, Lemma 0.17, pp. 12–13.
