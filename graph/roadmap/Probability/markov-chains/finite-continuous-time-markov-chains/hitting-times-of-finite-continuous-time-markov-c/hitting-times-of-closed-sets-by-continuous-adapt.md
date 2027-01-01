# Hitting times of closed sets by continuous adapted processes are stopping times

Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0})$ be a filtered measurable space and $(E,d)$ a metric space with its Borel $\sigma$-algebra. Let $X=(X_t)_{t\ge0}$ be an $(\mathcal F_t)$-adapted process in $E$ with continuous paths for every $\omega\in\Omega$. For a closed set $C\subseteq E$ put

$$\tau_C(\omega)=\inf\{t\ge0:X_t(\omega)\in C\}\qquad(\inf\varnothing=+\infty).$$

Then $\tau_C$ is an $(\mathcal F_t)$-stopping time: $\{\tau_C\le t\}\in\mathcal F_t$ for every $t\ge0$. No completeness or right-continuity of the filtration is needed.

If $C=\varnothing$, then $\tau_C=+\infty$ and $\{\tau_C\le t\}=\varnothing$ for every $t\ge0$.

If $C\ne\varnothing$, write $d(x,C)=\inf_{c\in C}d(x,c)$ and $D_t=(\mathbb Q\cap[0,t])\cup\{t\}$. The function $x\mapsto d(x,C)$ is continuous and vanishes exactly on $C$. For every $t\ge0$,

$$\{\tau_C\le t\}=\Bigl\{\omega:\inf_{s\in D_t}d(X_s(\omega),C)=0\Bigr\}.$$

The infimum is over a countable family of $\mathcal F_t$-measurable random variables.

In particular, the following times are stopping times for continuous adapted processes:

- For a process in $[0,1]$, the absorption time $\tau_{\{0,1\}}$.
- For a process in $[0,1]$ and $0<a<\tfrac12$, the first exit time from $(a,1-a)$, equal to $\tau_{[0,a]\cup[1-a,1]}$.
- For a process in a simplex, the hitting time of any closed face or any closed neighbourhood of a face.

## Depends on

- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Adapted processes](../../../stochastic-processes/adapted-processes/measurability-at-the-current-time.md) and [the stopping-time condition](../../../stochastic-processes/stopping-times/observable-stopping-decisions.md)
- [Hitting time from a specified starting time](../../../../Biology/population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/transition-densities-of-wright-fisher-diffusions/time-dependent-wright-fisher-diffusions/hitting-time-from-a-starting-time.md)
- [Metric spaces](../../../../Topology/metric-spaces/metric-spaces/separation-by-a-finite-real-distance.md) and [the Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Continuous maps](../../../../Topology/topological-spaces/continuous-map.md) and [closed sets](../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)

## Proof depends on

- [Closed preimages under continuous maps](../../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-iff-closed-preimages.md)
- [A nonempty closed set of times bounded below has a first time](../../../../Biology/population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/transition-densities-of-wright-fisher-diffusions/time-dependent-wright-fisher-diffusions/least-time-in-a-closed-set.md)
- [A visit bounds the hitting time from above](../../../../Biology/population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/transition-densities-of-wright-fisher-diffusions/time-dependent-wright-fisher-diffusions/hitting-time-bound-from-membership.md)
- [The distance to a set is 1-Lipschitz](../../../../Topology/metric-spaces/distance-to-a-set.md)
- [The distance to a nonempty set vanishes exactly on its closure](../../../../Topology/metric-spaces/distance-to-a-set-vanishes-exactly-on-the-closure.md)
- [Composition of continuous maps](../../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-maps-composite-continuous.md)
- [Density of the rationals](../../../../SetTheory/number-systems/archimedean-property-of-the-real-line/rational-density.md)
- [Heine–Borel](../../../../Topology/metric-spaces/heine-borel.md) and [attainment of the minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md)
- [Continuous maps are Borel measurable](../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md) and [composition of measurable maps](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/composition.md)
- [Measurability of countable infima](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/i-inf.md)

## Related result

For open targets, see [the metric-space statement under a right-continuous filtration](open-set-hitting-times-in-metric-spaces.md) and [the real-valued case, including a counterexample without right-continuity of the filtration](open-set-hitting-times-of-right-continuous-proc.md).

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), <https://doi.org/10.1007/978-1-4612-0949-2>, Ch. 1 (stopping times and hitting times).
