# Bounded exit rates prevent explosion

Let $Q=(q_{ij})$ be a stable conservative rate matrix on a nonempty countable set $I$.
Let $\zeta$ be the explosion time of its minimal continuous-time Markov chain, with
$\mathbb P_i$ denoting the law from state $i$. If the exit rates $q_j=-q_{jj}$ satisfy
$\sup_{j\in I}q_j<\infty$, then $\mathbb P_i(\zeta=\infty)=1$ for every $i\in I$.

## Depends on

- [Minimal chain](../jump-and-holding-time-construction-for-minimal-ctmcs.md): the countable-state construction from a rate matrix.
- [Explosion time](../minimal-ctmcexplosion-time.md): the supremum of the jump times.

## Proof depends on

- [Joint input law](../has-minimal-ctmcinput-law.md): independent holding times conditional on the jump chain.
- [Holding-time law](../minimal-ctmcholding-measure.md): an infinite hold at rate zero.
- [Scaling a gamma random variable](../../../../distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/gamma-scaling/gamma-measure-map-const-mul.md): scaling of rate-one exponential clocks.
- [Divergence of clock sums](../ae-tendsto-sum-clock-infinite-pi.md): almost-sure divergence for independent standard exponential clocks.

## Sources

- F. M. Spieksma, *Kolmogorov forward equation and explosiveness in countable state Markov processes*, *Annals of Operations Research* 241 (2016), 3–22, §2, Assumption 2.1 and Lemma 2.2(i) (numbering of the author's manuscript dated 10 January 2012).
