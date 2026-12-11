# Parameterized equilibrium existence without the positivity constraint

For a succinct symmetric network $P$ with initial configurations $\gamma_n$, the population question in §5.1 of the journal paper asks for an admissible size $n$ and one policy for that size. All $n$ players use the policy in their own roles; the resulting profile must be a Nash equilibrium from $\gamma_n$. Here not every player is required to win.

Theorem 30 treats this question for LTL objectives, including the restriction to memoryless candidate policies. Expand the passage from the positive tape simulation to the unconstrained question: specify the single succinct output family and its initial configurations, and verify the equivalence for the existential population quantifier, both with and without the memory bound of one state.

## Depends on

- [Succinct symmetric game networks](succinct-network.md)
- [Symmetric pure Nash equilibrium from a configuration](symmetric-equilibrium.md)

## Proof depends on

- [Halting and positive symmetric equilibria on some tape ring](positive-tape-rings.md)
- [The paired matching-pennies reduction for positive existence](positive-to-existence.md)

## Sources

- P. Bouyer, N. Markey and S. Vester, [“Nash equilibria in symmetric graph games with partial observation”](https://doi.org/10.1016/j.ic.2016.10.010), *Information and Computation* 254 (2017), 238–258, opening of §5.1, Theorem 30 and the paragraph following Lemma 32.
