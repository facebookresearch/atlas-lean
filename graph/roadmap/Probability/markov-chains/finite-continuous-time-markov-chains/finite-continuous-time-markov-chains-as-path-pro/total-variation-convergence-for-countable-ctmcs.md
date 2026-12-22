# Total-variation convergence to equilibrium for countable continuous-time chains

Let $Q=(q_{ij})$ be a stable conservative irreducible $Q$-matrix on a nonempty countable set $I$, and assume its [minimal chain](jump-and-holding-time-construction-for-minimal-ctmcs.md) is non-explosive from every state. If $\pi$ is a probability vector with $\pi Q=0$ coordinatewise, then for every initial state $i$, the time-$t$ law $P(t)(i,\cdot)$ converges to $\pi$ in total variation:

$$\lim_{t\to\infty}\sup_{A\subseteq I}\big|P(t)(i,A)-\pi(A)\big|=0.$$

No aperiodicity assumption is needed. Finite irreducible chains are included, since on a finite state space the exit rates are bounded and there is no explosion. In particular this applies when the invariant law is obtained by normalizing positive summable detailed-balance weights.

By [invariance and positive recurrence](positive-recurrence-and-invariance-for-countable-ctmcs.md), $\pi$ is stationary. For any fixed $\delta>0$, the discrete-time skeleton has transition matrix $P(\delta)$. A finite path of positive-rate jumps can be followed within $\delta$ with positive probability, with no further jump before $\delta$; hence the skeleton is irreducible. Its diagonal entry at $j$ is at least the probability $e^{-q_j\delta}$ of staying in $j$ over the entire interval, so it is aperiodic. The countable discrete-time convergence theorem therefore gives $p_{ij}(n\delta)\to\pi_j$ for each $j$.

Pointwise convergence to a probability vector on a countable set implies total-variation convergence. For a finite $F\subseteq I$, the supremum of the difference on sets contained in $F$ is bounded by $\sum_{j\in F}|p_{ij}(n\delta)-\pi_j|$, which tends to zero. The two masses of $I\setminus F$ differ by a quantity tending to zero, so choosing $F$ with $\pi(I\setminus F)$ arbitrarily small controls the tail in the total-variation distance. Finally a common Markov kernel does not increase total variation: for any event the kernel supplies weights in $[0,1]$, so the absolute difference of their integrals is at most the total mass of the positive part of the difference of the laws. For $t=n\delta+s$ with $0\le s<\delta$, use the kernel $P(s)$ and stationarity to bound the distance at $t$ by the distance at $n\delta$. This also shows the distance is nonincreasing in time.

## Depends on

- [Minimal continuous-time Markov chain on a countable state space](jump-and-holding-time-construction-for-minimal-ctmcs.md)
- [Invariant laws and positive recurrence](positive-recurrence-and-invariance-for-countable-ctmcs.md)

## Proof depends on

- [Non-explosion criteria and Kolmogorov equations on a countable state space](non-explosion-criteria-and-kolmogorov-equations.md)
- [Triangle inequality for total variation distance](../../../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist-triangle.md)

## Sources

- J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §§1.8 and 3.6 (the discrete- and continuous-time convergence theorems).
- K. Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*, §16.18, “Stationary and Limiting Distributions of Continuous-Time Chains.”
- M. Aldridge, [*Introduction to Markov Processes*, §20](https://mpaldridge.github.io/math2750/S20-long-term-jump.html), Theorem 20.3 (convergence without a periodicity hypothesis).
