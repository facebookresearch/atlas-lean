# Yamada–Watanabe pathwise uniqueness for Hölder-type diffusion coefficients

Let $b:\mathbb R\to\mathbb R$ be Lipschitz and let $\sigma:\mathbb R\to\mathbb R$ satisfy

$$|\sigma(x)-\sigma(y)|\le h(|x-y|)\qquad(x,y\in\mathbb R),$$

where $h$ is continuous and strictly increasing with $h(0)=0$ and $\int_0^\varepsilon h(u)^{-2}\,du=\infty$ for every $\varepsilon>0$. Then pathwise uniqueness holds for $dX_t=b(X_t)\,dt+\sigma(X_t)\,dB_t$: if $X$ and $Y$ are [weak solutions](gluing-two-weak-solutions-over-a-common-initial.md) on the same filtered probability space with the same Brownian motion and $X_0=Y_0$ almost surely, then $X$ and $Y$ are indistinguishable.

The condition covers $h(u)=C\sqrt u$. In particular it covers the Wright–Fisher coefficient $\sigma(x)=\sqrt{x(1-x)}$ on $[0,1]$, extended by $0$ outside $[0,1]$: on $[0,1]$ it is [$\frac12$-Hölder with constant $1$](../../../Biology/population-genetics/diffusion-theory/wright-fisher-diffusion-with-selection-and-mutat/abs-sqrt-mul-one-sub-sub-le.md), and for $x\in[0,1]$, $y<0$ one has $\sqrt{x(1-x)}\le\sqrt x\le\sqrt{x-y}$, symmetrically for $y>1$. It also covers Feller's coefficient $\sqrt{\gamma x^+}$ with $h(u)=\sqrt{\gamma u}$.

## Depends on

- [Yamada–Watanabe approximating functions](yamada-watanabe-approximating-functions-determin.md)
- [Gluing two weak solutions over a common initial value and Brownian motion](gluing-two-weak-solutions-over-a-common-initial.md)

## Proof depends on

- [Ito formula for Ito processes (time-dependent, localized)](../it-s-formula/ito-formula-for-ito-processes-time-dependent-loc.md)
- [Strong solutions of SDEs with Lipschitz coefficients](../sde-lipschitz-exists-unique.md)
- [Gronwall inequality in integral form](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Bound on the Itô correction for the Yamada–Watanabe smoothed difference](yamada-watanabe-ito-correction-bound.md)

## Expansion

The [Itô correction bound](yamada-watanabe-ito-correction-bound.md) controls the second-order term by $t/k$ at smoothing index $k$. To complete the proof, use the same compact-exit stopping time for both solutions, justify that the stopped stochastic integral has mean zero, and bound the stopped drift in terms of the expected absolute stopped difference. Then pass from the smooth approximations to the absolute value, apply the [Gronwall inequality](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md), and remove the stopping to obtain indistinguishability.

## Sources

- T. Yamada and S. Watanabe, *On the uniqueness of solutions of stochastic differential equations*, J. Math. Kyoto Univ. 11 (1971), 155–167, uniqueness theorem.
- Wikipedia contributors, *Yamada–Watanabe theorem*, <https://en.wikipedia.org/wiki/Yamada%E2%80%93Watanabe_theorem>, statement summary (background).
