# Asymptotic normality of Gaussian-divisible eigenvectors

Let $H_0$ be a symmetric generalized Wigner matrix and let $U$ be an independent standard GOE matrix, normalized so that its limiting spectral measure is supported on $(-2,2)$, that is with off-diagonal variance $1/N$. The matrix flow is the source's matrix Brownian motion $H_t=H_0+N^{-1/2}B_t$, where the $B_{ij}$ with $i<j$ and the $B_{ii}/\sqrt2$ are independent standard Brownian motions; the time scales below are read in that normalization. The source gives two regimes.

**At $t=N^{-1/4+\delta}$, for an arbitrarily small $\delta>0$.** Let $H_t$ solve the matrix Brownian motion of the source from $H_0$, and let $(\mathbf u_1(t),\dots,\mathbf u_N(t))$ be an eigenbasis of $H_t$. For every polynomial $P$ in $m$ variables and every $\varepsilon>0$, for large enough $N$,

$$\sup_{I\subset[\![1,N]\!],\,|I|=m,\,|\mathbf q|=1}\bigl|\mathbb E\,P\bigl((N\langle\mathbf q,\mathbf u_k(t)\rangle^2)_{k\in I}\bigr)-\mathbb E\,P\bigl((\mathscr N_j^2)_{j=1}^m\bigr)\bigr|\le CN^{\varepsilon-2\delta},$$

the $\mathscr N_j$ being independent standard Gaussians. By the rescaling of the source's §5.2 this transfers to the Ornstein–Uhlenbeck form $H_t=e^{-t/2}H_0+(1-e^{-t})^{1/2}U$.

**At $t=N^{-1+\varepsilon}$, for an arbitrarily small $\varepsilon>0$.** Here the initial matrix is a deterministic sequence $M_N$ and the eigenbasis is that of $M_N+\sqrt t\,W$ with $W$ a standard GOE matrix in the same normalization, off-diagonal variance $1/N$, the expectation being over $W$; the letter $G$ is kept for the Green function. Write $G(z)$ for the Green function along the flow, $m$ for the Stieltjes transform of the semicircle law and $\eta=\Im z$, and let $A_1(\mathbf q,\omega,\xi,N)$ be the event that

$$|\langle\mathbf q,G(z)\mathbf q\rangle-m(z)|<N^{\xi}\Bigl(\sqrt{\tfrac{\Im m(z)}{N\eta}}+\tfrac1{N\eta}\Bigr),\qquad\Bigl|\tfrac1N\operatorname{Tr}G(z)-m(z)\Bigr|<\tfrac{N^{\xi}}{N\eta}$$

for all $t\in[0,1]$ and all $z$ in the spectral domain $\mathbf S(\omega,N)=\{z=E+i\eta:|E|\le\omega^{-1},\ N^{-1+\omega}\le\eta\le\omega^{-1}\}$. Assume that for every $\omega>\xi>0$ and every $D>0$, for large enough $N$, $\mathbb P(A_1(\mathbf q,\omega,\xi,N)\mid M_N)\ge1-N^{-D}$. Then for every polynomial $P$ and every arbitrarily small $\alpha>0$ there is $c>0$ with the same difference at most $N^{-c}$, the supremum now over index sets $I\subset[\![\alpha N,(1-\alpha)N]\!]$ in the bulk.

The source states that hypothesis for a given sequence of unit vectors $\mathbf q=\mathbf q_N$ while taking the supremum over all $|\mathbf q|=1$; read strictly, the hypothesis is needed for every unit vector the supremum ranges over.

## Depends on

- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](dyson-eigenvector-flow-and-moment-flow.md)
- [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](../dyson-bm-bulk-and-edge-universality/gaussian-divisible-matrix-and-ou-flow.md)
- [Isotropic local semicircle law](../local-laws-and-rigidity/isotropic-local-semicircle-law.md), for $G$ and $m$
- [The multivariate Gaussian density](../../../distributions/continuous/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-eq-with-density.md)

## Proof depends on

- [Maximum principle and finite-speed relaxation of the eigenvector moment flow](emf-maximum-principle-and-finite-speed-propagation.md), from which each regime follows through the identification of the moment flow with the eigenvector observables, the definition of $f_t$ in §3 together with Theorem 3.1; the good set's probability bound (4.8) is what makes the relaxation estimate applicable.
- [Isotropic local semicircle law](../local-laws-and-rigidity/isotropic-local-semicircle-law.md), which supplies the good event with an arbitrarily small exponent.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, *Communications in Mathematical Physics* 350 (2017), no. 1, 231–278 (received 10 January 2016, accepted 19 January 2016), [DOI](https://doi.org/10.1007/s00220-016-2627-6); read in [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301) of 10 January 2016, §4, Corollary 4.4 with (4.10), §5.2 for the rescaling to the Ornstein–Uhlenbeck form, and §7, Theorem 7.1 with (7.1) and (7.2). The published version's numbering and text were not checked.
