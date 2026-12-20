# Integrability of the bracket on a finite horizon

Let $M$ be a real continuous local martingale with $M_0=0$ for a filtration satisfying the usual conditions, and let $A=\langle M\rangle$ be its bracket obtained by pasting the brackets of its bounded stops. Fix a deterministic $T<\infty$, $T\ge0$. Then $\mathbb E[A_T]<\infty$ if and only if $M$ is a true martingale on $[0,T]$ with $\sup_{0\le t\le T}\mathbb E[M_t^2]<\infty$. In that case $M^2-A$ is a true martingale on $[0,T]$ and $\mathbb E[M_t^2]=\mathbb E[A_t]$ for every $0\le t\le T$.

## Remarks

For a standard Brownian motion $B$, $B_t^2-t$ is a martingale and $\langle B\rangle_t=t$ (Eberle, §6.3, example following Corollary 6.25).

## Depends on

- [Local martingales and localization](local-martingales-and-localization.md)
- [Pasting bounded brackets at exit times](pasting-bounded-brackets-at-exit-times.md)

## Proof depends on

- [Doob's $L^2$ maximal inequality for right-continuous martingales](../stopping-times-and-martingale-problems/doob-l2-maximal-inequality-right-continuous.md)
- [Uniform integrability and convergence in $L^1$](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/scheff-s-lemma/uniform-integrable-tfae-of-tendsto-in-me.md)

## Sources

- A. Eberle, [*Stochastic Analysis*](https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/StoAn_19/StochasticAnalysis2019.pdf), November 1, 2019, §6.3, Theorem 6.20 and Corollary 6.25 (finite-horizon equivalence, compensated square, and expectation identity); the Brownian example following Corollary 6.25 (bracket of Brownian motion).
