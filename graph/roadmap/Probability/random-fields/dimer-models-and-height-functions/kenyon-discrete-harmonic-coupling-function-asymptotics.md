# Asymptotics of Kenyon's inverse Kasteleyn coupling function on Temperleyan domains

Let $U\subset\mathbb C$ be a bounded smooth Jordan domain with marked root point $b\in\partial U$. For fixed $z\in U$, let $F_0^U(z,w)$ and $F_1^U(z,w)$ be the unique functions holomorphic in $w\in U\setminus\{z\}$, each with principal part $1/[\pi(w-z)]$ at $w=z$, continuous up to the boundary and zero at $w=b$. The boundary values of $F_0^U(z,\cdot)$ have real part zero; those of $F_1^U(z,\cdot)$ have imaginary part zero. Write $\mathcal P_{jk}a=\operatorname{Re}a$ if $j=k$ and $\mathcal P_{jk}a=i\operatorname{Im}a$ if $j\ne k$.

For the lattice limit, let $P_\varepsilon$ be [marked Temperleyan approximations](kenyon-temperleyan-polyomino-and-approximation.md) admitting domino tilings. Take the case where $\partial U$ is straight and horizontal or vertical in a fixed neighborhood of $b$ and the corresponding lattice boundary is straight with that orientation there, apart from the removed root square. Let $C_\varepsilon(v,w)$ be the coupling entry with white source $v\in W_j$ and black target $w\in B_k$ in the interior dual, in the [signed lattice gauge](kenyon-square-grid-kasteleyn-laplacian.md). Write $C_0$ for the unit-mesh whole-plane coupling function (the inverse-entry limit on squares of side $2n$ centered at the origin), and $C_{0,\varepsilon}(v,w)=C_0(0,(w-v)/\varepsilon)$ for its entry in mesh $\varepsilon$. Let $R_j^U(v,w)$ be the regular part $F_j^U(v,w)-1/[\pi(w-v)]$, extended to $w=v$ by removal of the pole.

For every fixed $\xi>0$, the whole-plane-subtracted estimate of Theorem 13 is

$$
\varepsilon^{-1}\bigl(C_\varepsilon(v,w)-C_{0,\varepsilon}(v,w)\bigr)
=\mathcal P_{jk}R_j^U(v,w)+o(1).
$$

The error tends to zero uniformly for lattice sites in the interior that are at least $\xi$ from the boundary of the lattice region. This estimate requires no fixed lower bound on $|w-v|$: it includes pairs approaching the same interior point. On compact subsets of the interior off-diagonal pair domain the theorem also gives the form without the whole-plane subtraction:

$$
\varepsilon^{-1}C_\varepsilon(v,w)=\mathcal P_{jk}F_j^U(v,w)+o(1).
$$

## Depends on

- [Temperleyan polyominos and the marked boundary approximation](kenyon-temperleyan-polyomino-and-approximation.md)
- [Discrete analyticity and boundary data of Kenyon’s coupling function](kenyon-discrete-coupling-boundary-data.md)
- [Fourier formula for the whole-plane domino coupling function](kenyon-whole-plane-domino-coupling-function.md)

## Proof depends on

- [Discrete Dirichlet Green-function formula for Kenyon’s coupling function](kenyon-discrete-dirichlet-green-dipole.md)
- [Large-distance asymptotics of the whole-plane domino coupling function](kenyon-whole-plane-domino-coupling-asymptotics.md)
- [Planar Dirichlet inner product and Green's function](../gaussian-free-field/continuum-dirichlet-inner-product-and-green-function.md)

## Expansion

State the convergence of scaled lattice Dirichlet Green-function differences, and the corresponding local convergence and boundary normalization of their discrete harmonic conjugates. Track the Dirichlet Green-function normalization separately from the normalization of the analytic coupling kernel. For the remaining smooth marked Jordan-domain case, state the shrinking-flat regime of §5.3: the lattice boundary must be horizontal or vertical in a neighborhood of the removed mark of radius $\delta(\varepsilon)$ tending to zero sufficiently slowly. The proof at the end of Theorem 13 uses limiting domains that coincide with $U$ outside the $2\delta$ neighborhood and are flat within the $\delta$ neighborhood. State and link the normalized-map convergence to the identity and the kernel comparison via Proposition 15, Eqs. (7)–(8). This extension is a separate prerequisite from the fixed-flat estimate, not an assertion for arbitrary Temperleyan discretizations.

- Prove that for a white source $v \in W_0$ in a simply connected region, $\operatorname{Re} C_\varepsilon(v, \cdot) = G(v + \varepsilon, \cdot) - G(v - \varepsilon, \cdot)$, where $G$ is the Dirichlet Green's function of the graph $B_0'(P_\varepsilon)$ with $\Delta G(w_1, \cdot) = \delta_{w_1}$ ([Discrete Dirichlet Green-function formula for Kenyon’s coupling function](kenyon-discrete-dirichlet-green-dipole.md)).
- Prove that on the whole lattice $\varepsilon \mathbb Z^2$ the rescaled difference $\varepsilon^{-1}(G_0(v + \varepsilon, w) - G_0(v - \varepsilon, w))$ equals $\operatorname{Re} \frac{1}{\pi (w - v)} + O(|w - v|^{-2})$ (Kenyon, 1999, arXiv:math-ph/9910002v1, proof of Lemma 17, p. 19).
- Prove that for $v$ within $O(\varepsilon)$ of an interior point $z_1$ and $w$ within $O(\varepsilon)$ of $z_2 \ne z_1$, the rescaled difference $\varepsilon^{-1}(G(v + \varepsilon, w) - G(v - \varepsilon, w))$ converges to $2 \partial_{x_1} g_U(z_1, z_2)$, where $g_U$ is the continuous Dirichlet Green's function of $U$ with $\Delta g_U(z_1, \cdot) = \delta_{z_1}$ for $\Delta = -\partial_x^2 - \partial_y^2$ (Kenyon, 1999, arXiv:math-ph/9910002v1, Lemma 17 and its proof, pp. 19–20).
- Prove that $2\, d g_U(z_1, z_2) = F_0(z_1, z_2)\, dx_1 + F_1(z_1, z_2)\, dy_1$, the exterior derivative taken in the first variable (stated without proof in Kenyon, 1999, arXiv:math-ph/9910002v1, Corollary 18, p. 20).
- Prove that the convergence of $\varepsilon^{-1} \operatorname{Re} C_\varepsilon(v, \cdot)$ gives local convergence of $\varepsilon^{-1} \operatorname{Im} C_\varepsilon(v, \cdot)$, with the additive constant fixed by vanishing at the removed root (stated without proof in Kenyon, 1999, arXiv:math-ph/9910002v1, proof of Theorem 13, p. 16).
- Prove that the limit of $\varepsilon^{-1} C_\varepsilon(v, \cdot)$ is an analytic function with the defining properties of $F_0^U(v, \cdot)$ (stated without proof in Kenyon, 1999, arXiv:math-ph/9910002v1, proof of Theorem 13, p. 16).
- Prove that $G(v + \varepsilon, w) - G(v - \varepsilon, w) = G_0(v + \varepsilon, w) - G_0(v - \varepsilon, w) + o(1)$ when $|w - v| = o(1)$ (Kenyon, 1999, arXiv:math-ph/9910002v1, proof of Theorem 13, p. 16, and proof of Lemma 17, pp. 19–20).
- Prove that for $w \in B_0$, $C_\varepsilon(v, w) = C_{0,\varepsilon}(v, w) + o(1)$ when $|w - v| = o(1)$ (Kenyon, 1999, arXiv:math-ph/9910002v1, proof of Theorem 13, p. 16).
- Prove that for $w \in B_1$, $C_\varepsilon(v, w) = C_{0,\varepsilon}(v, w) + o(1)$ when $|w - v| = o(1)$ (stated without proof in Kenyon, 1999, arXiv:math-ph/9910002v1, proof of Theorem 13, p. 16).
- Prove that when $v$ and $w$ stay a fixed distance apart, $\varepsilon^{-1} C_{0,\varepsilon}(v, w) = \mathcal P_{jk} \frac{1}{\pi (w - v)} + o(1)$ for $v \in W_j$, $w \in B_k$ (stated without proof in Kenyon, 1999, arXiv:math-ph/9910002v1, remark after Theorem 13, p. 15).

## Sources

- R. Kenyon, [*Conformal invariance of domino tiling*](https://doi.org/10.1214/aop/1019160260), Ann. Probab. 28 (2000), 759–795, [author version, arXiv:math-ph/9910002v1](https://arxiv.org/pdf/math-ph/9910002v1), §5.3, pp. 14–16, Theorem 13 (the regular correction and four parity projections, the off-diagonal simplification, and the fixed-flat and simply connected cases); the last paragraph of its proof, p. 16, and Proposition 15, pp. 17–18 (the shrinking-flat extension); Theorem 11, pp. 12–13 (the large-distance whole-plane term); Lemma 17, pp. 19–20 (the Green-function differences).
- R. Kenyon, [*Dominos and the Gaussian free field*](https://doi.org/10.1214/aop/1015345599), Ann. Probab. 29 (2001), 1128–1137, [author version, arXiv:math-ph/0002027v1](https://arxiv.org/pdf/math-ph/0002027v1), §2.2 for the normalized analytic Neumann Green-function formulation and §2.3, Eq. (4) and Proposition 2.2, pp. 4–5, for the use of the limiting kernels in the distinct-point height moments.
- arXiv:math-ph/9910002v1 (1999), read; published as R. Kenyon, *Annals of Probability* 28(2):759–795, 2000. The step locators follow this version.
