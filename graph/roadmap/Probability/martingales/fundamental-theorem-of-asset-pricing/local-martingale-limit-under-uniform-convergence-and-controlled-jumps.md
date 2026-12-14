# Local-martingale limit under uniform convergence and controlled jumps

All processes live on a filtered probability space $(\Omega,\mathcal F,(\mathcal F_t)_{0\le t\le T},\mathbb P)$ satisfying the usual conditions. Let $X$ be an adapted càdlàg process on a finite time interval $[0,T]$, and let $(M^n)_{n\ge 1}$ be a sequence of càdlàg martingales such that $M^n_0=X_0=0$ for every $n$. Suppose:

1. $\sup_{0\le t\le T}|M^n_t-X_t|$ converges to $0$ in probability as $n\to\infty$.
2. There are increasing stopping times $(\eta_k)_{k\ge 1}$ that converge stationarily to $T$—for almost every outcome, $\eta_k=T$ for all sufficiently large $k$—and integrable random variables $\theta_k$ such that $X_{t\wedge\eta_k}\ge\theta_k$ almost surely for every $t\in[0,T]$.
3. For every stopping time $\tau$ and every $n$, the positive and negative jump parts of these càdlàg versions satisfy $(\Delta M^n_\tau)^+\le(\Delta X_\tau)^+$ and $(\Delta M^n_\tau)^-\le(\Delta X_\tau)^-$ almost surely.

Then there are increasing stopping times $(\sigma_m)$ converging stationarily to $T$ such that each stopped process $X^{\sigma_m}$ is a martingale; in this sense, $X$ is a local martingale on $[0,T]$.

## Proof

For each $n$, define

$$
\tau_n=\inf\{t>0:X_t>n\text{ or }M^n_t>X_t+1\text{ or }M^n_t<X_t-1\}\wedge T.
$$

The càdlàg paths of $X$ are bounded on $[0,T]$, and uniform convergence in probability gives $\mathbb P(\tau_n<T)\to0$. Choose a strictly increasing subsequence $(n_j)$ such that $\mathbb P(\tau_{n_j}<T)<2^{-j}$, and put $\sigma_m=(\inf_{j\ge m}\tau_{n_j})\wedge\eta_m$. The first Borel–Cantelli lemma and the stationary convergence of $\eta_m$ make $(\sigma_m)$ increase stationarily to $T$. For $j\ge m$, before $\sigma_m$ the process $M^{n_j}$ remains within one of $X$; at $\sigma_m$, negative-jump domination and the lower bound by $\theta_m$ give a common integrable lower bound for $M^{n_j}_{t\wedge\sigma_m}$. Fatou's lemma makes $X_{t\wedge\sigma_m}$ integrable. Positive-jump domination then gives an integrable upper bound, so dominated convergence upgrades the convergence to $L^1$ and shows that $X^{\sigma_m}$ is a martingale.

## Depends on

- [Local martingales and localization](../quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Filtrations and stopping times](../stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Proof depends on

- [First Borel–Cantelli lemma for outer measures](../../foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Convergence in probability via subsequential a.s. convergence](../../convergence-of-measures/convergence-in-probability/convergence-in-probability-iff-subsequen.md)
- [Optional stopping for right-continuous martingales](../stopping-times-and-martingale-problems/optional-stopping-right-continuous.md)
- [Fatou's lemma](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

State and link the remaining martingale fact used in the proof: an $L^1$ limit of martingales is a martingale.

## Sources

- M. De Donno and M. Pratelli, [“On a lemma by Ansel and Stricker”](http://www.dm.unipi.it/~pratelli/research/AS-lemma.pdf), *Séminaire de Probabilités XL*, Lecture Notes in Mathematics 1899 (2007), 411–414, Theorem 1, in the special case $M^n_0=X_0=0$ used at the start of its proof.
