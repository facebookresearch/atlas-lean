# The square-lattice Kasteleyn Laplacian on the black parity classes

On the square lattice of mesh $\varepsilon$, color the sites as in the [Temperleyan convention](kenyon-temperleyan-polyomino-and-approximation.md). Put weights $1,i,-1,-i$ on the east, north, west and south edges from every white site. Let $D$ be the white-by-black matrix of those weights, acting on functions of the black sites, and let $D^*$ be its conjugate transpose. For finitely supported $f$ on the black sites, the operator $D^*D$ preserves each black parity class $B_0,B_1$ and on each acts by

$$(D^*Df)(v)=4f(v)-f(v+2\varepsilon)-f(v-2\varepsilon)-f(v+2i\varepsilon)-f(v-2i\varepsilon).$$

This is the positive graph Laplacian with spacing $2\varepsilon$, without a mesh-dependent prefactor.

## Depends on

- [Kasteleyn orientation and Kasteleyn matrix of a planar graph](kasteleyn-orientation-and-matrix.md)
- [Temperleyan polyominos and the marked boundary approximation](kenyon-temperleyan-polyomino-and-approximation.md)

## Proof depends on

None.

## Sources

- R. Kenyon, [*Conformal invariance of domino tiling*](https://doi.org/10.1214/aop/1019160260), Ann. Probab. 28 (2000), 759–795, [author version, arXiv:math-ph/9910002v1](https://arxiv.org/pdf/math-ph/9910002v1), §§3.1–3.3 and Fig. 4, pp. 7–9 (unit mesh); §5.3, pp. 14–15, for the mesh convention.
