# Local-martingale limit under uniform convergence and controlled jumps

Let $X$ be an adapted càdlàg process on a finite time interval $[0,T]$, and let $(M^n)_{n\ge 1}$ be a sequence of martingales. Suppose:

1. $\sup_{0\le t\le T}|M^n_t-X_t|$ converges to $0$ in probability as $n\to\infty$.
2. There are increasing stopping times $(\eta_k)_{k\ge 1}$ that converge stationarily to $T$—for almost every outcome, $\eta_k=T$ for all sufficiently large $k$—and integrable random variables $\theta_k$ such that $X_{t\wedge\eta_k}\ge\theta_k$ almost surely for every $t\in[0,T]$.
3. For every stopping time $\tau$ and every $n$, the positive and negative jump parts satisfy $(\Delta M^n_\tau)^+\le(\Delta X_\tau)^+$ and $(\Delta M^n_\tau)^-\le(\Delta X_\tau)^-$ almost surely.

Then $X$ is a local martingale.

## Proof

After passing to a subsequence, define

$$
\tau_n=\inf\{t>0:X_t>n\text{ or }M^n_t>X_t+1\text{ or }M^n_t<X_t-1\}\wedge T
$$

so that $\sum_n\mathbb P(\tau_n<T)<\infty$, and put $\sigma_m=(\inf_{n\ge m}\tau_n)\wedge\eta_m$. The first Borel–Cantelli lemma and the stationary convergence of $\eta_m$ make $(\sigma_m)$ a localizing sequence. Before $\sigma_m$, the processes $M^n$ remain within one of $X$; at $\sigma_m$, negative-jump domination and the lower bound by $\theta_m$ give a common integrable lower bound for $M^n_{t\wedge\sigma_m}$. Fatou's lemma makes $X_{t\wedge\sigma_m}$ integrable. Positive-jump domination then gives an integrable upper bound, so dominated convergence upgrades the convergence to $L^1$ and shows that $X^{\sigma_m}$ is a martingale.

## Depends on

- [Local martingales and localization](../quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)

## Proof depends on

- [First Borel–Cantelli lemma for outer measures](../../foundations/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Fatou's lemma](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- M. De Donno and M. Pratelli, [“On a lemma by Ansel and Stricker”](http://www.dm.unipi.it/~pratelli/research/AS-lemma.pdf), *Séminaire de Probabilités XL*, Lecture Notes in Mathematics 1899 (2007), 411–414, Theorem 1.
