# Subag's local first-moment asymptotic

In an energy interval shrinking to a level below the threshold, the expected number of pure spherical $p$-spin critical points has an explicit local asymptotic expressed through a shifted-GOE determinant.

Let $p\ge3$, let $\mu_{\mathrm{sc}}$ be the semicircle law on $[-2,2]$, let $X_{N-1}$ be GOE in that normalization, and for $u<-E_\infty(p)$ set

$$
\mathfrak S(u)=\int_{-2}^2\frac{1}{\sqrt{(p-1)/p}\,\lambda-u}\,\mu_{\mathrm{sc}}(d\lambda),
$$

$$
\mathfrak C_N(u)=\omega_N\left(\frac{p-1}{2\pi}(N-1)\right)^{(N-1)/2}
\sqrt{\frac N{2\pi}}e^{-Nu^2/2}
\mathbb E\!\left[\det\!\left(X_{N-1}-\sqrt{\frac N{N-1}\frac p{p-1}}uI\right)\right].
$$

**Lemma (Subag, 2017, Lemma 18).** If $J_N=(a_N,b_N)$ satisfies $a_N,b_N\to u<-E_\infty(p)$, then

$$
\mathbb E[\operatorname{Crt}_N(J_N)]
=(1+o(1))\mathfrak C_N(b_N)
\int_{J_N}\exp\{-N(u+\mathfrak S(u))(v-b_N)\}\,dv.
$$

## Depends on

- [Pure spherical p-spin Hamiltonian and critical-point counters](../pure-spherical-p-spin-hamiltonian.md): $\operatorname{Crt}_N(J_N)$
- [Auffinger–Ben Arous–Černý annealed complexity of spherical p-spin glasses](../auffinger-ben-arous-cerny-annealed-complexity.md): the threshold $E_\infty(p)$
- [Kac–Rice formula for critical points on spheres](../kac-rice-formula-for-critical-points-on-spheres.md): the first-moment determinant integral
- [Conditional shifted-GOE Hessian law of the pure spherical p-spin model](../conditional-hessian-law-of-pure-spherical-p-spin.md): the shifted-GOE determinant law

## Proof depends on

- [Ben Arous–Guionnet large deviation principle](../../../../Probability/large-deviations/ben-arous-guionnet-large-deviations/ben-arous-guionnet-ldp.md): spectral large deviations used in the determinant estimates
- [Semicircle logarithmic potential and GOE extreme-eigenvalue rate function](../goe-determinant-representation-and-semicircle-potential.md): the extreme-eigenvalue and logarithmic-potential asymptotics

## Sources

- E. Subag, "The complexity of spherical $p$-spin models—A second moment approach", *The Annals of Probability* 45 (2017), 3385–3450, [doi:10.1214/16-AOP1139](https://doi.org/10.1214/16-AOP1139); [arXiv:1504.02251v2](https://arxiv.org/abs/1504.02251v2), Eqs. (8.1)–(8.2), Lemma 18 at Eq. (8.4), and its proof in §8.4.
