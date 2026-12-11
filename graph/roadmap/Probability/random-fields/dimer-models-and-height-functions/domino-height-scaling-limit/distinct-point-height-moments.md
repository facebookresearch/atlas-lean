# Pairing formula for distinct-point domino height moments

Let $U\subset\mathbb C$ be a bounded smooth Jordan domain with a marked boundary point $b$, and let $P_\varepsilon$ be Temperleyan approximations in the sense of Kenyon: the boundaries are within $O(\varepsilon)$ of $\partial U$, the lattice boundary follows its local oriented tangent half-space, and the removed root square is within $O(\varepsilon)$ of $b$. Let $h_\varepsilon^0=h_\varepsilon-\mathbb E h_\varepsilon$ be the centered [integer Thurston height](../thurston-dimer-height-function.md) of a uniform domino tiling, with common deterministic boundary normalization.

For any positive even $k$, choose pairwise distinct interior points $p_1,\ldots,p_k$ and lattice corners $x_i^\varepsilon$ in $P_\varepsilon$ within $O(\varepsilon)$ of $p_i$. Let $K_U$ be the Dirichlet kernel of $(-\Delta_U)^{-1}$, with singular part $(2\pi)^{-1}\log(1/|z-w|)$. Then

$$
\lim_{\varepsilon\downarrow0}\mathbb E\!\left[\prod_{i=1}^k h_\varepsilon^0(x_i^\varepsilon)\right]
=\left(\frac{16}{\pi}\right)^{k/2}
 \sum_{\mathcal P}\prod_{\{i,j\}\in\mathcal P}K_U(p_i,p_j),
$$

where $\mathcal P$ runs once over each pairing of $\{1,\ldots,k\}$. In Kenyon's notation the Green function is $g^D=-K_U$. This formula is off the diagonals: no point is repeated, and it makes no estimate uniform as two of the points merge.

## Depends on

- [Thurston height function](../thurston-dimer-height-function.md)
- [Planar Dirichlet inner product and Green's function](../../gaussian-free-field/continuum-dirichlet-inner-product-and-green-function.md)

## Proof depends on

- [Determinant of the skew reciprocal-difference matrix](skew-reciprocal-difference-determinant.md)
- [Kenyon's conformal invariance of distinct-point height moments](../kenyon-conformal-invariance-of-domino-tilings.md)
- [Asymptotics of the inverse Kasteleyn coupling function](../kenyon-discrete-harmonic-coupling-function-asymptotics.md)
- [Conformal invariance of the planar Dirichlet Green function](../../gaussian-free-field/conformal-invariance-of-dirichlet-inner-product-and-green-function.md)

## Sources

- R. Kenyon, [*Dominos and the Gaussian free field*](https://doi.org/10.1214/aop/1015345599), Ann. Probab. 29 (2001), 1128–1137. [Author version, arXiv:math-ph/0002027v1](https://arxiv.org/pdf/math-ph/0002027v1), §2.1 (pp. 3–4), §2.2 (p. 4, Green-function sign), §2.3 (p. 5, Proposition 2.2), and §3 (pp. 6–7, Eq. (6) and Proposition 3.2).
- R. Kenyon, [*Conformal invariance of domino tiling*](https://doi.org/10.1214/aop/1019160260), Ann. Probab. 28 (2000), 759–795. [Author version, arXiv:math-ph/9910002v1](https://arxiv.org/pdf/math-ph/9910002v1), §§5.3 and 6.1, for the coupling asymptotics (Theorem 13) and the determinant-integral argument (Proposition 20 and its proof).
