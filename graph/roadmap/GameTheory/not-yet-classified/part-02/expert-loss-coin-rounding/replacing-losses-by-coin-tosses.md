# Rounding fractional losses to random bits

For any finite horizon, nonempty finite
expert set, causal binary policy $D$ and deterministic loss array $p$ in $[0,1]$, let $B$ consist of
independent Bernoulli bits of means $p_{ti}$. The policy obtained by averaging $D$ over past
bits has cumulative loss equal to the expected binary decision loss. The expected best-expert
loss after rounding is at most the original best-expert loss. Consequently the regret of the
averaged policy is at most the expected regret of $D$ on $B$.

## Sources

- Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §18.5.1, Theorem 18.5.1 and its proof, pp. 323–324.
