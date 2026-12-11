# A birth–death chain is a stochastic matrix

Let `a` and `b` be step probabilities that
are nonnegative and sum to at most `1` at every state `i ≤ N`, and that vanish at the endpoints,
`a 0 = b 0 = a N = b N = 0`. Then the chain's transition matrix `Matrix.of (prob a b N)` is
row-stochastic.

## Sources

- derived here, from the one-step expectation `BirthDeathChain.sum_prob_mul` at the interior states and from `BirthDeathChain.prob_zero` and `BirthDeathChain.prob_last` at the endpoints.
