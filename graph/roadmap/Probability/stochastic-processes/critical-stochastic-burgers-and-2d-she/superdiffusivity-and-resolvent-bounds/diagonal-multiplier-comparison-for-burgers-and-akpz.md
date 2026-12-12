# Diagonal multiplier comparison for the 2D Burgers and AKPZ creation operators

A pointwise bound on the momentum-loop multiplier in the diagonal contraction gives the corresponding quadratic-form bound by a diagonal Laplacian multiplier; the recursive AKPZ and stochastic Burgers multipliers satisfy these bounds uniformly in the Fourier cutoff.

Let $Z_1$ and $Z_2$ be positive operators diagonal in chaos and Fourier variables, with multipliers $\zeta^1_n$ and $\zeta^2_n$. For the regularized 2D AKPZ creation operator, if

$$
\sum_{\ell+m=k_1}(K^N_{\ell,m})^2\,\zeta^1_{n+1}(\ell,m,k_2,\ldots,k_n)
\le \zeta^2_n(k_1,\ldots,k_n),
$$

then

$$
\langle Z_1\mathcal{A}_+^N\varphi,\mathcal{A}_+^N\varphi\rangle_{\mathrm{diag}}
\le 4\lambda^2\langle(-\mathcal{L}_0)Z_2\varphi,\varphi\rangle;
$$

the reverse pointwise inequality gives the reverse quadratic-form inequality. For the regularized 2D stochastic Burgers creation operator, the analogous implication replaces the kernel square by the cutoff $J^N_{\ell,m}$ and the right-hand side by $\pi^{-2}\langle(-\mathcal{L}^{\mathfrak{w}}_0)Z_2\varphi,\varphi\rangle$, where $\mathcal{L}^{\mathfrak{w}}_0$ has Fourier symbol $-\frac12\sum_i(\mathfrak{w}\cdot k_i)^2$.

For the resolvent multipliers used in the continued-fraction recursion, the lattice sums differ by a cutoff-uniform bounded error from their two-dimensional radial-angular integrals. Evaluating those integrals produces the next AKPZ lower or upper multiplier and, for stochastic Burgers, the next power $\theta_{k+1}=1-\theta_k/2$ of the logarithmic multiplier.

## Depends on

- [Diagonal and off-diagonal contractions of the 2D Burgers and AKPZ creation operators](diagonal-and-off-diagonal-contractions-for-burgers-and-akpz.md)

## Proof depends on

- [Diagonal and off-diagonal contractions of the 2D Burgers and AKPZ creation operators](diagonal-and-off-diagonal-contractions-for-burgers-and-akpz.md)

## Sources

- G. Cannizzaro, D. Erhard, and F. Toninelli, *The stationary AKPZ equation: logarithmic superdiffusivity*, Comm. Pure Appl. Math. 76 (2023), 3044–3103, Lemmas 3.7–3.9 and Appendix C, Lemmas C.2, C.5, and C.7, [Wiley](https://doi.org/10.1002/cpa.22108).
- L. A. Haunschmid-Sibitz, *Scaling Limits and Critical Phenomena in Interacting Particle Systems*, PhD thesis, TU Wien (2024), Chapter 3 (joint with D. De Gaspari), Lemma 3.4.8 and Appendix 3.A, Lemmas 3.A.2 and 3.A.4, [TU Wien](https://repositum.tuwien.at/handle/20.500.12708/201133).
