# Asymptotic normality of Gaussian-divisible eigenvectors

This is the symmetry class $\beta=1$: let $H_0$ be a **symmetric** generalized Wigner matrix. The matrix flow is the source's matrix Brownian motion $H_t=H_0+N^{-1/2}B_t$, where the $B_{ij}$ with $i<j$ and the $B_{ii}/\sqrt2$ are independent standard Brownian motions, independent of $H_0$; the time scale below is read in that normalization.

Let $\delta\in(0,1/4)$, let $t=N^{-1/4+\delta}$, let $H_t$ solve that flow from $H_0$, and let $(\mathbf u_1(t),\dots,\mathbf u_N(t))$ be an orthonormal eigenbasis of $H_t$, ordered by increasing eigenvalue. For every polynomial $P$ in $m$ variables and every $\varepsilon>0$, for large enough $N$,

$$\sup_{I\subset[\![1,N]\!],\,|I|=m,\,|\mathbf q|=1}\bigl|\mathbb E\,P\bigl((N\langle\mathbf q,\mathbf u_k(t)\rangle^2)_{k\in I}\bigr)-\mathbb E\,P\bigl((\mathscr N_j^2)_{j=1}^m\bigr)\bigr|\le CN^{\varepsilon-2\delta},$$

the $\mathscr N_j$ being independent standard Gaussians, where $C$ depends on $P$, $\varepsilon$ and $\delta$ but not on $\mathbf q$.

The same estimate holds for the Ornstein–Uhlenbeck form $H_t=e^{-t/2}H_0+(1-e^{-t})^{1/2}U$, with $U$ an independent standard GOE matrix normalized so that its limiting spectral measure is supported on $[-2,2]$, that is with off-diagonal variance $1/N$, at every time $t\ge N^{-1/4+\delta}$.

## Depends on

- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](dyson-eigenvector-flow-and-moment-flow.md)
- [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](../dyson-bm-bulk-and-edge-universality/gaussian-divisible-matrix-and-ou-flow.md)
- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)

## Proof depends on

- [Global relaxation of the eigenvector moment flow by the maximum principle](emf-relaxation/global-relaxation-maximum-principle.md), from which the estimate follows through the identification of the moment flow with the eigenvector observables, the definition of $f_t$ in §3 together with Theorem 3.1.
- [The resolvent control events are overwhelmingly likely](emf-relaxation/resolvent-control-events-are-likely.md): the good set's probability bound (4.8) is what makes the relaxation estimate applicable.
- [Isotropic local semicircle law](../local-laws-and-rigidity/isotropic-local-semicircle-law.md), which supplies the good event with an arbitrarily small exponent.

## Remarks

The source's claims beyond the statement above. The opening of Section 4 restricts it to the symmetric ensemble and says that the Hermitian case follows by the same arguments after changes of notation.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, read in [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301) of 10 January 2016, §4, Corollary 4.4 with (4.10), and §5.2 for the Ornstein–Uhlenbeck form and the times it covers. Published as *Communications in Mathematical Physics* 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6).
