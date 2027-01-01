# Time averages for unbounded nonnegative continuous-time chain rewards

Let $X$ be the minimal continuous-time Markov chain on a nonempty countable set
$I$, with $q_{ij}\ge0$ for $i\ne j$ and finite exit rates
$q_i=-q_{ii}=\sum_{j\ne i}q_{ij}$. Assume that the chain is irreducible,
non-explosive from every state and positive recurrent. Denote its stationary
probability law by $\pi$.

For a chain with at least two states, positive recurrence means that the mean
elapsed time from each starting state to its first return after departure is
finite, counting the initial holding time. A single absorbing state is positive
recurrent by convention.

For every initial state and each fixed function $f:I\to[0,\infty)$, almost surely

$$
\lim_{T\to\infty}\frac{1}{T}\int_0^T f(X_t)\,dt
=\sum_{j\in I}\pi_j f(j).
$$

The function takes finite values but need not be bounded or integrable under
$\pi$. If the sum diverges, the time average tends to $+\infty$. On a singleton
both sides equal the reward at the absorbing state.

## Depends on

- [Jump chain and holding times of a minimal continuous-time chain](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/jump-and-holding-time-construction-for-minimal-ctmcs.md)
- [Invariant laws and positive recurrence](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/positive-recurrence-and-invariance-for-countable-ctmcs.md)

## Proof depends on

- [Return cycles and normalized expected state occupation](return-cycles-and-normalized-expected-state-occupation.md)
- [Measurable functions of independent random variables are independent](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md)
- [Integrating a countable sum of nonnegative functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/nonnegative-series.md)
- [Renewal-reward theorem](../../point-processes/renewal-processes/renewal-reward-theorem.md) for integrable cycle rewards with a bound on the unfinished reward
- [Monotone convergence](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md) for increasing truncations

## Background

- [Ergodic theorem from a balanced law](../../../Chemistry/chemical-kinetics/regeneration-of-stochastic-reaction-networks/ergodic-of-balanced.md) treats bounded observables and assumes a finite mean jump rate under the balanced law.

## Expansion

Distinguish finite mean cycle duration from finite mean cycle reward. Include
the unfinished cycle in the average and allow an infinite stationary mean.

## Sources

The time-average formula is derived here using the return-cycle convention of
[Invariant laws and positive recurrence](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/positive-recurrence-and-invariance-for-countable-ctmcs.md)
and the partial-reward convention of the [renewal-reward theorem](../../point-processes/renewal-processes/renewal-reward-theorem.md).
