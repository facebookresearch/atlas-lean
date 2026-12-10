# Stochastic integral against a semimartingale

Let $X$ be a [semimartingale](semimartingale.md) and let $H$ be an adapted process with càdlàg paths. Let $(\pi_n)$ be partitions of $[0, \infty)$ with mesh tending to $0$, and for $s \in \pi_n$ let $s'$ be the next point of $\pi_n$. Then for every $a \ge 0$ the Riemann sums

$$\sum_{s \in \pi_n,\ s < t} H_s\,(X_{s' \wedge t} - X_s)$$

converge as $n \to \infty$, in probability uniformly for $t \in [0, a]$, and almost surely along a subsequence. The limit $(H_-\bullet X)_t$, also written $\int_{(0, t]} H_{s-}\, dX_s$, is the stochastic integral of $H_-$ against $X$. It does not depend on the semimartingale decomposition of $X$. For a decomposition $X = X_0 + M + A$ it is the sum of the stochastic integral of $H_-$ against the strict local martingale $M$, a local martingale, and $\int_{(0, t]} H_{s-}\, dA_s$, the pathwise defined Stieltjes integral of $H_-$ with respect to the finite variation part $A$ (Definition 6.14).

## Depends on

- [Semimartingale](semimartingale.md): $X$, its decompositions and strict local martingales.

## Proof depends on

No proof is written here yet.

## Sources

- A. Eberle, *Stochastic Analysis*, lecture notes, University of Bonn, version of November 1, 2019, <https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/StoAn_19/StochasticAnalysis2019.pdf>, Section 6.2, Definitions 6.13 and 6.14 and Theorem 6.15.
