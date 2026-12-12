# Asymptotic normality of Gaussian-divisible eigenvectors, as a statement

Let $H_0$ be a symmetric generalized Wigner matrix, let $H_t$ solve the matrix Ornstein–Uhlenbeck flow from it, and let $(\mathbf u_1(t),\dots,\mathbf u_N(t))$ be an eigenbasis of $H_t$. Two regimes are claimed.

With $t=N^{-1/4+\delta}$ for an arbitrarily small $\delta>0$: for every polynomial $P$ in $m$ variables and every $\varepsilon>0$, for large enough $N$,

$$\sup_{I\subset[\![1,N]\!],\,|I|=m,\,|\mathbf q|=1}\bigl|\mathbb E\,P\bigl((N\langle\mathbf q,\mathbf u_k(t)\rangle^2)_{k\in I}\bigr)-\mathbb E\,P\bigl((\mathscr N_j^2)_{j=1}^m\bigr)\bigr|\le CN^{\varepsilon-2\delta},$$

with $\mathscr N_j$ independent standard Gaussians.

With $t=N^{-1+\varepsilon}$ and the isotropic good event holding with probability $1-N^{-D}$ conditionally on the initial matrix: for every polynomial $P$ there is $c>0$ with the same difference at most $N^{-c}$, the supremum now over index sets inside the bulk $[\![\alpha N,(1-\alpha)N]\!]$.

## Depends on

- [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](../dyson-bm-bulk-and-edge-universality/gaussian-divisible-matrix-and-ou-flow.md)
- [The multivariate Gaussian density](../../../distributions/continuous/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-eq-with-density.md)

## Proof depends on

- [Maximum principle and finite-speed relaxation of the eigenvector moment flow](emf-maximum-principle-and-finite-speed-propagation.md), from which each regime follows by the duality between the moment flow and the eigenvector observables.
- [Isotropic local semicircle law](../local-laws-and-rigidity/isotropic-local-semicircle-law.md), which supplies the good event with an arbitrarily small exponent.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, *Communications in Mathematical Physics* 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); read in [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301) of 10 January 2016, §4, Corollary 4.4 with (4.10), and §7, Theorem 7.1 with (7.1) and (7.2). The published version's numbering and text were not checked.
