# Time averages of a positive recurrent continuous-time chain

Let $X$ be the minimal continuous-time Markov chain on a nonempty countable set $I$ with
rates $q_{ij}\ge 0$ for $i\ne j$ and $q_{ii}=-\sum_{j\ne i}q_{ij}$ finite. Suppose the chain
is irreducible, non-explosive from every state and positive recurrent. Write $\pi$ for its
stationary probability law.

For each function $f:I\to[0,\infty)$ and every initial state, almost surely

$$
\lim_{T\to\infty}\frac{1}{T}\int_0^T f(X_t)\,dt
=\sum_{j\in I}\pi_j f(j).
$$

No bound on $f$ is required. If the series diverges, the limit is $+\infty$.
For a single absorbing state both sides are just the value of $f$ there.

## Depends on

- [Jump-and-holding-time construction of a minimal CTMC](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/jump-and-holding-time-construction-for-minimal-ctmcs.md)
- [Invariant laws and positive recurrence](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/positive-recurrence-and-invariance-for-countable-ctmcs.md): positive recurrence uses the mean time to return after departure, including the initial holding time.

## Proof depends on

- [Strong Markov property at almost surely finite stopping times](../../markov-chains/markov-and-strong-markov-properties/strong-markov-chain-ae-finite.md) for the embedded jump chain.
- [Renewal-reward theorem](../../point-processes/renewal-processes/renewal-reward-theorem.md) for integrable cycle rewards subject to the partial-reward bound.

## Background

- [Ergodic theorem from a balanced law](../../../Chemistry/chemical-kinetics/regeneration-of-stochastic-reaction-networks/ergodic-of-balanced.md) treats bounded functions and assumes a finite mean jump rate under the balanced law.

## Expansion

Separate the independence of successive return cycles, including their holding times, from
the identification of expected occupation in one cycle divided by mean cycle length with
$\pi$. For an unbounded reward, distinguish integrability of the cycle reward from finiteness
of the cycle length. Cover both finite and infinite stationary means.

## Sources

The time-average formula is derived here using the return-cycle convention of
[Invariant laws and positive recurrence](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/positive-recurrence-and-invariance-for-countable-ctmcs.md)
and the partial-reward convention of the [renewal-reward theorem](../../point-processes/renewal-processes/renewal-reward-theorem.md).
