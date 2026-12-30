# Coefficient truncation stability for Itô processes

Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\mathbb P)$ be a filtered probability space and $B$ a real $(\mathcal F_t)$-Brownian motion: adapted, with continuous paths, $B_0=0$, and each increment $B_t-B_s$ ($s\le t$) independent of $\mathcal F_s$ with law $\mathcal N(0,t-s)$. Let $X_t=X_0+\int_0^tb_s\,ds+\int_0^t\sigma_s\,dB_s$ be an [Itô process](ito-processes-and-their-quadratic-variation.md): $b,\sigma$ progressively measurable with $\int_0^t|b_s|\,ds<\infty$ and $\int_0^t\sigma_s^2\,ds<\infty$ almost surely for every $t$. For $n\ge1$ let

$$\tau_n=\inf\Bigl\{t\ge0:\ \int_0^t|b_s|\,ds+\int_0^t\sigma_s^2\,ds+|X_t|\ge n\Bigr\},$$

and for $K>0$ let $b^K=b\,\mathbf 1_{\{|b|\le K\}}$, $\sigma^K=\sigma\,\mathbf 1_{\{|\sigma|\le K\}}$ and $X^K_t=X_0+\int_0^tb^K_s\,ds+\int_0^t\sigma^K_s\,dB_s$. Then for every $n$ and $T>0$, as $K\to\infty$,

$$\sup_{t\le T}\Bigl|\int_0^{t\wedge\tau_n}b^K_s\,ds-\int_0^{t\wedge\tau_n}b_s\,ds\Bigr|\to0\ \text{almost surely},\qquad \sup_{t\le T}\Bigl|\int_0^{t\wedge\tau_n}\sigma^K_s\,dB_s-\int_0^{t\wedge\tau_n}\sigma_s\,dB_s\Bigr|\to0\ \text{in probability},$$

and for every $f\in C^{1,2}([0,\infty)\times\mathbb R)$ Itô's formula for $f(t\wedge\tau_n,X^K_{t\wedge\tau_n})$, with coefficients $(b^K,\sigma^K)$, converges term by term in probability, uniformly on $[0,T]$, to the corresponding expression for $f(t\wedge\tau_n,X_{t\wedge\tau_n})$ with coefficients $(b,\sigma)$.

The stopping at $\tau_n$ controls the integrals of the coefficients but not the coefficients themselves. For the deterministic $\sigma_s=s^{-1/4}$ and $b=0$, $\sigma$ is unbounded near $0$ but $\int_0^t\sigma_s^2\,ds=2\sqrt t$; no stopping time that is positive with positive probability bounds $\sigma$ on $[0,\tau]$, and the truncations satisfy $\mathbb E\bigl(\int_0^t\sigma^K\,dB-\int_0^t\sigma\,dB\bigr)^2=2K^{-2}\to0$ for $t\ge K^{-4}$, recovering the Wiener integral $\int_0^t s^{-1/4}dB_s\sim\mathcal N(0,2\sqrt t)$.

## Depends on

- [Itô processes and their quadratic variation](ito-processes-and-their-quadratic-variation.md)
- [Localized Itô integral and integrals up to stopping times](../it-integral/localized-ito-integral-and-integrals-up-to-stopp.md)
- [Convergence in measure in the textbook ε-formulation](../../convergence-of-measures/convergence-in-probability/tendsto-in-measure-iff-tendsto-measure-a.md)

## Proof depends on

- [Hitting times of closed sets by continuous adapted processes are stopping times](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Norm of an integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Martingale property for progressive integrands](../it-integral/martingale-ito-integral-of-is-progressiv.md)
- [Continuous modification of the Itô integral](../it-integral/ito-integral-continuous-modification.md)
- [Itô isometry for progressive integrands](../it-integral/lintegral-ito-integral-sq-of-is-progress.md)
- [Difference isometry](../it-integral/ito-integral-isometry-sub.md)
- [Doob's $L^2$ maximal inequality in continuous time](../../martingales/doob-s-maximal-inequalities/lintegral-i-sup-sq-le-of-continuous.md)
- [An almost everywhere convergent subsequence from convergence in measure](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/convergence-in-measure/almost-everywhere-subsequence-from-convergence-in-measure.md)
- [Continuity on a compact uniform space implies uniform continuity](../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md)
- [Itô's formula for Itô processes with bounded coefficients](ito-formula-for-ito-processes-with-bounded-coeff.md)
- [Wiener integrals of deterministic integrands are Gaussian](../it-integral/wiener-integrals-of-deterministic-integrands-are-gaussian.md)

## Expansion

- Progressive measurability of the two truncations, the stopping-time property of $\tau_n$ up to completion and the almost sure bound $\int_0^{\tau_n}(|b_s|+\sigma_s^2)\,ds\le n$.
- Almost sure uniform convergence of the stopped drift integrals.
- The stopped martingale estimate

    $$
    \mathbb E\sup_{0\le t\le T}\left|\int_0^{t\wedge\tau_n}(\sigma_s^K-\sigma_s)\,dB_s\right|^2
    \le 4\,\mathbb E\int_0^{T\wedge\tau_n}\sigma_s^2\mathbf 1_{\{|\sigma_s|>K\}}\,ds\longrightarrow 0.
    $$

- Almost sure uniform convergence of $X^K$ to $X$ on $[0,T\wedge\tau_n]$ along a subsequence of every sequence of levels tending to infinity.
- On $\{|X_0|<n\}$, eventual confinement of the selected paths to $[-n-1,n+1]$ up to $T\wedge\tau_n$. On $\{|X_0|\ge n\}$, stopping at time zero and equality of the two stopped paths.
- A bounded $C^{1,2}$ modification with bounded derivatives agreeing with $f$ on $[0,T]\times[-n-1,n+1]$, and boundedness and uniform continuity of $f$, $\partial_t f$, $\partial_x f$ and $\partial_{xx}f$ there.
- Termwise uniform convergence in probability of the stopped formulas on $[0,T]$ for the full limit $K\to\infty$.
- The unbounded deterministic example, its truncation error variance and its Gaussian integral law.

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), <https://link.springer.com/book/10.1007/978-1-4612-0949-2>, localization of stochastic integrals (statement and proof).
