# Zvonkin-Veretennikov strong well-posedness with bounded measurable drift

With uniformly elliptic Lipschitz diffusion coefficient, a merely bounded measurable drift still yields a unique strong solution, by removing the drift with a Zvonkin transformation.

**Theorem (Zvonkin–Veretennikov).** Let $b:[0,\infty)\times\mathbb R^d\to\mathbb R^d$ be bounded and Borel measurable, and let $\sigma:[0,\infty)\times\mathbb R^d\to\mathbb R^{d\times d}$ be bounded, Borel measurable in $(t,x)$, Lipschitz continuous in $x$ uniformly in $t$, and uniformly elliptic: $\xi^\top\sigma\sigma^\top(t,x)\xi\ge\lambda|\xi|^2$ for some $\lambda>0$ and all $t,x,\xi$. Then for every $x\in\mathbb R^d$ the equation

$$dX_t=b(t,X_t)\,dt+\sigma(t,X_t)\,dB_t,\qquad X_0=x,$$

has a strong solution on any filtered probability space carrying a $d$-dimensional Brownian motion $B$, and pathwise uniqueness holds. In dimension $d=1$ the Lipschitz condition may be weakened to Hölder continuity of exponent $\tfrac12$ in $x$, uniformly in $t$, with $\sigma$ still bounded, bounded away from zero and Borel in $(t,x)$ (Zvonkin).

## Expansion

Obtain a weak solution by Girsanov's theorem from the driftless equation, and prove Krylov-type occupation estimates for it. Solve the parabolic resolvent equation associated with the generator to build a Zvonkin transformation that is a C^1 diffeomorphism with Holder derivatives and removes the drift. For $\sigma$ Lipschitz in $x$, show the transformed equation has Lipschitz-type coefficients in a Sobolev sense and prove pathwise uniqueness for it. In dimension one with $\sigma$ only $\tfrac12$-Hölder in $x$, the volatility need not have a locally integrable derivative, before or after the transformation; there use local time instead. First, the argument for [Hölder-type diffusion coefficients](../yamada-watanabe-pathwise-uniqueness-holder-1-2-d.md), applied uniformly in $t$, gives pathwise uniqueness and hence uniqueness in law for the driftless equation, and a bounded change of drift carries uniqueness in law over to the full equation. Second, let $X$ and $Y$ be two solutions with the same Brownian motion and the same initial value. Since $|\sigma(t,x)-\sigma(t,y)|^2\le C|x-y|$, the local time of $X-Y$ at zero vanishes, so by Tanaka's formula $\max(X,Y)$ is again a solution with that initial value. By uniqueness in law it has the law of $X$ and the law of $Y$, and therefore $X=Y$. Conclude strong existence from weak existence and pathwise uniqueness by the Yamada-Watanabe theorem.

## Depends on

- [Yamada–Watanabe theorem: weak existence and pathwise uniqueness](../yamada-watanabe-theorem-weak-existence-pathwise.md)
- [Strong solutions of SDEs with Lipschitz coefficients](../../sde-lipschitz-exists-unique.md)

## Proof depends on

- [Yamada–Watanabe theorem: weak existence and pathwise uniqueness](../yamada-watanabe-theorem-weak-existence-pathwise.md)
- [Girsanov's theorem for bounded progressive drift](../../it-s-formula/girsanov-theorem-for-bounded-progressive-drift.md)
- [Itô's formula for Itô processes with locally integrable coefficients](../../it-s-formula/ito-formula-for-ito-processes-time-dependent-loc.md)
- [Krylov's estimate for Ito processes](krylov-estimate-for-ito-processes.md)
- [Yamada–Watanabe pathwise uniqueness for Hölder-type diffusion coefficients](../yamada-watanabe-pathwise-uniqueness-holder-1-2-d.md)

## Sources

- A. K. Zvonkin, A transformation of the phase space of a diffusion process that removes the drift, Mathematics of the USSR-Sbornik 22 (1974), 129-149, <https://doi.org/10.1070/SM1974v022n01ABEH001689>.
- A. Yu. Veretennikov, On strong solutions and explicit formulas for solutions of stochastic integral equations, Mathematics of the USSR-Sbornik 39 (1981), 387-403, <https://doi.org/10.1070/SM1981v039n03ABEH001522>.
