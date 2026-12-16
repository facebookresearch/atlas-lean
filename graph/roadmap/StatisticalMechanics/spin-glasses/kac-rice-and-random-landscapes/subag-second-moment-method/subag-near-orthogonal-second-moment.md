# Subag's near-orthogonal second-moment upper bound

In an energy interval shrinking to a level below the threshold, the expected number of ordered critical-point pairs whose overlap also shrinks to zero is at most the square of the corresponding first-moment asymptotic.

Let $p\ge3$, let $u<-E_\infty(p)$, and use $\mathfrak S(u)$ and $\mathfrak C_N(u)$ from Subag's local first-moment asymptotic. For $B\subset\mathbb R$ and $\rho\in(0,1)$, write

$$
[\operatorname{Crt}_N(B)]_2^\rho
=[\operatorname{Crt}_N(B,(-\rho,\rho))]_2.
$$

**Lemma (Subag, 2017, Lemma 19).** Suppose $J_N=(a_N,b_N)$ satisfies $a_N,b_N\to u$, and let $\rho_N>0$ satisfy $\rho_N\to0$. Then

$$
\mathbb E[[\operatorname{Crt}_N(J_N)]_2^{\rho_N}]
\le(1+o(1))\left(
\mathfrak C_N(b_N)
\int_{J_N}\exp\{-N(u+\mathfrak S(u))(v-b_N)\}\,dv
\right)^2.
$$

Together with the local first-moment asymptotic, this gives

$$
\limsup_{N\to\infty}
\frac{\mathbb E[[\operatorname{Crt}_N(J_N)]_2^{\rho_N}]}
{(\mathbb E[\operatorname{Crt}_N(J_N)])^2}\le1.
$$

## Depends on

- [Pure spherical p-spin Hamiltonian and critical-point counters](../pure-spherical-p-spin-hamiltonian.md): the one- and two-point counters
- [Auffinger–Ben Arous–Černý annealed complexity of spherical p-spin glasses](../auffinger-ben-arous-cerny-annealed-complexity.md): the threshold $E_\infty(p)$
- [Subag's local first-moment asymptotic](subag-local-first-moment-asymptotic.md): $\mathfrak S$, $\mathfrak C_N$, and the matching first-moment expression
- [Subag's refined two-point Kac–Rice determinant formula](subag-two-point-kac-rice.md): the near-zero-overlap integral
- [Subag's conditional correlated Hessian-pair law](subag-correlated-hessian-pair.md): the correlated shifted-GOE pair and rank-two perturbations

## Proof depends on

- [Ben Arous–Guionnet large deviation principle](../../../../Probability/large-deviations/ben-arous-guionnet-large-deviations/ben-arous-guionnet-ldp.md): spectral large deviations used in the determinant bounds
- [Semicircle logarithmic potential and GOE extreme-eigenvalue rate function](../goe-determinant-representation-and-semicircle-potential.md): extreme-eigenvalue and logarithmic-potential estimates
- [Subag's conditional correlated Hessian-pair law](subag-correlated-hessian-pair.md): control of correlated determinants and finite-rank perturbations

## Sources

- E. Subag, "The complexity of spherical $p$-spin models—A second moment approach", *The Annals of Probability* 45 (2017), 3385–3450, [doi:10.1214/16-AOP1139](https://doi.org/10.1214/16-AOP1139); [arXiv:1504.02251v2](https://arxiv.org/abs/1504.02251v2), Lemma 19, Eq. (8.5), and its proof in §§8.3 and 8.5.
