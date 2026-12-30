# Comparison for backward equations under F-expectations

Let $T>0$ and let $(\mathcal F_t)_{0\le t\le T}$ be the augmented filtration of a real Brownian motion on $(\Omega,\mathcal F,P)$. Write $L^2_t=L^2(\Omega,\mathcal F_t,P)$ and let $L^2_{\mathcal F}(0,T)$ be the space of real progressive processes $y$ with $E\int_0^T |y_s|^2\,ds<\infty$.

Let $\mathcal E$ be a translation-invariant $\mathcal F$-expectation on $L^2_T$ dominated by the g-expectation $\mathcal E_\mu$ of $\mu|z|$, for some $\mu>0$. Let $f:\Omega\times[0,T]\times\mathbb R\to\mathbb R$ be uniformly Lipschitz in $y$ with $f(\cdot,\cdot,y)\in L^2_{\mathcal F}(0,T)$ for every $y$. Use the conventions of [Existence and uniqueness for backward equations under F-expectations](existence-and-uniqueness-for-backward-equations-under-f-expectations.md).

For $X,X'\in L^2_T$ and $\varphi\in L^2_{\mathcal F}(0,T)$ let $Y,Y'\in L^2_{\mathcal F}(0,T)$ solve, almost surely for each $t\in[0,T]$,

$$
\begin{aligned}
Y_t &= \mathcal E\Big[X+\int_t^T f(s,Y_s)\,ds\,\Big|\,\mathcal F_t\Big],\\
Y'_t &= \mathcal E\Big[X'+\int_t^T \big(f(s,Y'_s)+\varphi_s\big)\,ds\,\Big|\,\mathcal F_t\Big].
\end{aligned}
$$

**Theorem.** If $X'\ge X$ almost surely and $\varphi\ge0$ $dP\times dt$-almost everywhere, then $Y'\ge Y$ $dP\times dt$-almost everywhere. Equality $dP\times dt$-almost everywhere holds if and only if $X'=X$ almost surely and $\varphi=0$ $dP\times dt$-almost everywhere.

## Depends on

- [Augmented Brownian filtration](../is-augmented-brownian-filtration.md): the filtration $(\mathcal F_t)$.
- [Filtration-consistent nonlinear expectations](filtration-consistent-nonlinear-expectations.md): $\mathcal F$-expectations and their conditional expectations.
- [g-expectation](g-expectation.md): the dominating expectation $\mathcal E_\mu$.
- [Existence and uniqueness for backward equations under F-expectations](existence-and-uniqueness-for-backward-equations-under-f-expectations.md): the backward equation, domination and translation invariance.

## Proof depends on

- [Existence and uniqueness for backward equations under F-expectations](existence-and-uniqueness-for-backward-equations-under-f-expectations.md): uniqueness and continuous versions of the solutions.
- [Conditional F-expectations are time-consistent and monotone](conditional-f-expectations-are-time-consistent-and-monotone.md): time consistency, locality and the equality criterion for ordered variables.
- [F-expectation martingales solve dominated backward equations](f-expectation-martingales-solve-dominated-backward-equations.md): the representation of conditional expectations of fixed terminal variables.
- [Supermartingales under dominated F-expectations](supermartingales-under-dominated-f-expectations.md): optional sampling for continuous $\mathcal E$-martingales with square-integrable maxima.
- [Conditional domination of F-expectations](conditional-domination-of-f-expectations.md): the upper bound on conditional increments.
- [Basic properties of g-expectations](basic-properties-of-g-expectations.md): monotonicity of conditional g-expectations.
- [Itô's formula for Itô processes with locally integrable coefficients](../../it-s-formula/ito-formula-for-ito-processes-time-dependent-loc.md): the time-dependent Itô formula.
- [Doob's $L^2$ maximal inequality in continuous time](../../../martingales/doob-s-maximal-inequalities/lintegral-i-sup-sq-le-of-continuous.md): the square-integrable maximum of a continuous square-integrable martingale.
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md): the stopping-time property of first hitting times.
- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md): the integral inequality for nonnegative integrable functions.

## Expansion

- The stopping-time comparison estimate for the positive part of $Y_t-Y'_t$ in terms of the driver difference up to a stopping time $\tau\in[t,T]$ with $Y_\tau\le Y'_\tau$ almost surely, for the continuous versions of the solutions.

## Sources

- F. Coquet, Y. Hu, J. Mémin and S. Peng, “Filtration-consistent nonlinear expectations and related g-expectations”, *Probability Theory and Related Fields* 123 (2002), 1–27, <https://doi.org/10.1007/s004400100172>; publisher-hosted version of record (Springer): Section 6, equation (6.2), Theorem 6.2.
