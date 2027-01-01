# Worst-case nondeterministic clocks for Las Vegas fine-grained reductions

Let $A$ be a decision problem with time scale $2^n$ and let $B$ have a unique answer to each valid query of size $s$, with time scale $b(s)\ge 1$. Suppose that for some fixed $\eta>0$ there is a [nondeterministic certifier](certifying-oracle-answers.md) for the complete answer with running time $O(1+b(s)^{1-\eta})$ on every branch. This includes guessing and writing the reply. A branch must either return the correct answer or fail, and at least one must succeed. For Boolean replies the hypothesis is $B\in\mathrm{NTIME}(b^{1-\eta})\cap\mathrm{coNTIME}(b^{1-\eta})$.

Suppose $A$ has a [zero-error fine-grained reduction](zero-error-fine-grained-reductions.md) to $B$. For every $\varepsilon>0$ there are $\delta>0$ and a Las Vegas reduction making valid adaptive queries. With exact replies, it terminates almost surely and every terminating run is correct. Its own work $W$ includes query preparation and access to replies. For each fixed input of sufficiently large size $n$, the bounds over the reduction's coins are

$$
\mathbb E[W]\le 2^{(1-\delta)n},\qquad
\mathbb E\!\left[\sum_{i=1}^q b(s_i)^{1-\varepsilon}\right]\le 2^{(1-\delta)n},
$$

where $q$ and the query sizes $s_i$ may depend on the coins. The empty sum is zero. For polynomial time scales count a size-zero query as size one. The reduction and certifier use the same word operations, with $O(n)$-bit words at this exponential scale.

**Theorem.** For some $\delta'>0$,

$$
A\in\mathrm{NTIME}\bigl(2^{(1-\delta')n}\bigr)
\cap\mathrm{coNTIME}\bigl(2^{(1-\delta')n}\bigr).
$$

Both time bounds are worst-case bounds over all branches, including guesses of coins on which the reduction would never halt. Neither requires a separate bound on adaptive rounds.

## Depends on

- [Fine-grained reductions with zero error](zero-error-fine-grained-reductions.md)
- [Nondeterministic certificates for oracle answers](certifying-oracle-answers.md)

## Proof depends on

- [Two-sided nondeterministic simulation of adaptive certified oracle replies](two-sided-nondeterministic-simulation-of-adaptive-certified-oracle-replies.md)
- [Timeout for a computation of bounded expected cost](../../../ComputerScience/randomized-algorithms/probabilistic-analysis-tools/timeout-at-floor.md)
- [Markov's inequality](../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)

## Expansion

Find a single terminating coin path with small combined cost. Specify a computable clock for the simulation that charges certification work and rejects every timeout without certifying either answer.

## Sources

The zero-error extensions for Boolean and unique non-Boolean replies are derived here.
