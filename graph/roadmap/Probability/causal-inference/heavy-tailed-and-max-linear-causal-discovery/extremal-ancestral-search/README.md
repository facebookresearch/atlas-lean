# Consistency of Extremal Ancestral Search

Fix a finite heavy-tailed linear model on a directed acyclic graph with positive edge weights and independent continuous disturbances with comparable regularly varying upper tails and negligible lower tails. Observe all variables in independent copies of the model. If each marginal density satisfies the von Mises condition for the common tail index and the number of upper observations tends to infinity while its fraction tends to zero, then Extremal Ancestral Search applied to the rank estimates returns a topological order with probability tending to one.

## Idea

A population tail coefficient into a variable is one exactly when its starting vertex is an ancestor. Among the remaining variables, the largest incoming coefficient of a root stays below one, whereas a variable with a remaining ancestor has score one. That gap makes the ordering stable when every estimated coefficient is close enough to its population value. The rank estimates converge for each pair, so with a fixed number of variables all the errors are small together with high probability.

## Statements

- [Consistency of the sample EASE order](ease-sample-consistency.md)
- [The greedy EASE ordering rule](ease-ordering-rule.md): defines the permutation computed from a matrix of scores.
- [Population EASE returns a topological order](ease-population-order.md): identifies the valid choices when the population coefficients are known.
- [Consistency of the empirical causal tail coefficients](ease-tail-coefficient-consistency.md): controls each off-diagonal error.
- [Relative localization of an intermediate upper order statistic](intermediate-upper-order-statistic-localization.md): compares the sampled cutoff with its population quantile.
- [EASE stability under a half-gap perturbation](ease-half-gap-stability.md): bounds the chance that an estimated score matrix leads to a wrong order.
