# Haar concentration on the special orthogonal groups

For $N\ge1$ let $SO(N)$ be the compact group of real orthogonal $N\times N$ matrices of determinant $1$, with its Haar probability measure and the distance given by the Hilbert–Schmidt norm,

$$
\|U-U'\|_{HS}=\Bigl(\sum_{i,j=1}^N(U_{ij}-U'_{ij})^2\Bigr)^{1/2}.
$$

There is a constant $c>0$, independent of $N$, such that the following holds for every $N\ge3$ and every $L>0$. Let $F:SO(N)\to\mathbb R$ satisfy $|F(U)-F(U')|\le L\|U-U'\|_{HS}$ for all $U,U'\in SO(N)$, and let $U$ be Haar distributed. Then for every $t\ge0$,

$$
\mathbb P\bigl(|F(U)-\mathbb EF(U)|\ge t\bigr)\le2\exp\Bigl(-\frac{cNt^2}{L^2}\Bigr).
$$

## Depends on

- [The special orthogonal group is compact](../../GroupTheory/linear-groups/orthogonal-and-unitary-groups/is-compact-special-orthogonal-group.md)
- [Haar measure](../../MeasureTheory/haar-measure/is-haar-measure.md)

## Proof depends on

The curvature and functional-inequality inputs described under Expansion.

## Expansion

First compare the statement with the cited theorem: the distance on $SO(N)$, the normalization in the dimension $N$, the range of $N$, and the explicit constant given there. A good expansion gives pages to the Ricci curvature of $SO(N)$ for the Riemannian metric induced by the Hilbert–Schmidt inner product, whose lower bound grows linearly in $N$, and to the concentration of Lipschitz functions on a compact Riemannian manifold with a positive lower bound on the Ricci curvature, directly or through a logarithmic Sobolev inequality.

## Related results

- [Lévy's spherical isoperimetric and concentration of measure inequality](../../Geometry/convex-geometry/convex-bodies/extremal-volume-and-area-bounds/john-dvoretzky-and-santalo/levy-spherical-concentration-of-measure.md)

## Sources

- E. S. Meckes, *The Random Matrix Theory of the Classical Compact Groups*, Cambridge Tracts in Mathematics 218, Cambridge University Press, 2019, §5.3, Theorem 5.17 (not read; unverified).
- M. Gromov and V. D. Milman, *A topological application of the isoperimetric inequality*, American Journal of Mathematics 105 (1983), 843–854, for the concentration on the groups $SO(N)$ through their Ricci curvature (not read; unverified).
