# Joint Gaussian moments of domino height eigenmode pairings

Let $U\subset\mathbb C$ be a bounded smooth Jordan domain with marked boundary point $b$. Use Kenyon's Temperleyan approximations $P_\varepsilon$ at mesh $\varepsilon$: the boundaries are within $O(\varepsilon)$ of $\partial U$, the lattice boundary follows its local oriented tangent half-space, and the removed root square is within $O(\varepsilon)$ of $b$. Let $h_\varepsilon^0$ be the centered [integer Thurston height](../thurston-dimer-height-function.md) of a uniform tiling, with a common boundary normalization.

Write $(f_j)_{j\ge1}$ for a real $L^2(U)$-orthonormal Dirichlet eigenbasis, with $-\Delta f_j=\lambda_j f_j$ and $\lambda_j>0$. Take the Dirichlet functions to be zero off $U$ when pairing with lattice corners. For $V_\varepsilon=P_\varepsilon\cap\varepsilon\mathbb Z^2$ put

$$
C_j^{(\varepsilon)}=\varepsilon^2\sum_{x\in V_\varepsilon}f_j(x)h_\varepsilon^0(x).
$$

For every finite list of indices $j_1,\ldots,j_k$ (repetitions are allowed), the expectations $\mathbb E\prod_{a=1}^k C_{j_a}^{(\varepsilon)}$ converge to the corresponding moments of independent centered real Gaussians indexed by the eigenmodes, with variance $16/(\pi\lambda_j)$ in mode $j$. For odd $k$ the limit is zero. For positive even $k$ it is

$$
\left(\frac{16}{\pi}\right)^{k/2}
 \sum_{\mathcal P}\prod_{\{a,b\}\in\mathcal P}\frac{\delta_{j_a,j_b}}{\lambda_{j_a}},
$$

where $\delta$ is the Kronecker delta and $\mathcal P$ ranges over unordered pairings of the $k$ list positions. This moment statement concerns Dirichlet eigenfunction pairings, not repeated evaluations of the height at one lattice corner.

## Depends on

- [Thurston height function](../thurston-dimer-height-function.md)
- [Planar Dirichlet inner product and Green's function](../../gaussian-free-field/continuum-dirichlet-inner-product-and-green-function.md)

## Proof depends on

- [Pairing formula for distinct-point domino height moments](distinct-point-height-moments.md)

The Dirichlet Green-function eigenbasis identity and Gaussian moment pairing are used in the cited argument.

## Sources

- R. Kenyon, [*Dominos and the Gaussian free field*](https://doi.org/10.1214/aop/1015345599), Ann. Probab. 29 (2001), 1128–1137. In the [author version, arXiv:math-ph/0002027v1](https://arxiv.org/pdf/math-ph/0002027v1), see §2.2 (p. 4, Lemma 2.1) and §3 (p. 7, the calculation of mixed moments of $C_j^{(\varepsilon)}$ and their identification by Wick's theorem immediately before Lemma 3.3).
