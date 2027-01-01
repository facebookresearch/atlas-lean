# Krylov-Rockner strong solutions with singular integrable drift

Brownian motion perturbed by a singular drift in a Ladyzhenskaya–Prodi–Serrin integrability class has a unique strong solution.

**Theorem (Krylov–Röckner).** Let $T>0$, $p,q\in(1,\infty)$ with $\frac dp+\frac2q<1$, and let $b:[0,T]\times\mathbb R^d\to\mathbb R^d$ be Borel measurable with

$$\|b\|_{L^q_tL^p_x}=\Bigl(\int_0^T\Bigl(\int_{\mathbb R^d}|b(t,x)|^p\,dx\Bigr)^{q/p}dt\Bigr)^{1/q}<\infty .$$

Then for every $x\in\mathbb R^d$ the equation $dX_t=b(t,X_t)\,dt+dB_t$, $X_0=x$, has a strong solution on $[0,T]$ on any filtered probability space carrying a $d$-dimensional Brownian motion $B$, it satisfies $\int_0^T|b(t,X_t)|\,dt<\infty$ almost surely, and pathwise uniqueness holds in the class of solutions with this integrability.

## Expansion

For $p\ge2$, construct weak solutions by Girsanov's theorem, using Krylov-type estimates in mixed Lebesgue norms to verify Novikov's condition. The remaining case is $d=1$ and $1<p<2$, where this step does not apply and weak existence needs another argument: for $p=1.5$, $q=8$ and $b(t,x)=|x|^{-0.6}$ on $0<|x|<1$, zero elsewhere, $\int_0^T|b(s,B_s)|^2\,ds$ is infinite for the Brownian motion started at $0$. Solve the backward Kolmogorov equation with the singular drift in parabolic Sobolev spaces and use its solution in a Zvonkin-type change of variables. Prove pathwise uniqueness for the transformed equation through a stochastic Gronwall argument with a maximal-function estimate. Apply the Yamada-Watanabe principle to obtain a strong solution.

## Depends on

- [Yamada–Watanabe theorem: weak existence and pathwise uniqueness](../yamada-watanabe-theorem-weak-existence-pathwise.md)

## Proof depends on

- [Yamada–Watanabe theorem: weak existence and pathwise uniqueness](../yamada-watanabe-theorem-weak-existence-pathwise.md)
- [Girsanov–Meyer theorem for continuous local martingales](../continuous-semimartingales-bdg-and-girsanov/girsanov-theorem-for-continuous-local-martingales.md)
- [Novikov and Kazamaki criteria for uniform integrability of stochastic exponentials](../continuous-semimartingales-bdg-and-girsanov/novikov-and-kazamaki-martingale-criteria.md)
- [Krylov's estimate for Ito processes](krylov-estimate-for-ito-processes.md)

## Sources

- N. V. Krylov and M. Rockner, Strong solutions of stochastic equations with singular time dependent drift, Probability Theory and Related Fields 131 (2005), 154-196, Theorem 1.1, <https://doi.org/10.1007/s00440-004-0361-z>.
