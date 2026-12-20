# Bayesian contextual prediction factorizes the expert mixture causally

Take a finite nonempty family of conditional laws for labels in a finite alphabet, indexed
by contexts. Start with a positive prior on experts. On a fixed stream of contexts and labels,
after $t$ observations reweight each expert by its prior times its likelihood on that prefix.
The weighted next-label prediction is normalized for every next context. The product of these
predictions through time $n$ equals the prior mixture of the experts' whole-stream likelihoods.
Against each expert, the cumulative excess log loss is the log ratio of its posterior to
prior weight, at most the negative log prior weight in nats. All expert rows are positive.
No distribution of contexts is needed.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part II, Exercise II.20(b–d), p. 271, asks for causal factorization of the conditional product mixture under a capacity-achieving prior in supervised log-loss prediction. The finite pathwise factorization for an arbitrary positive prior, posterior update and exact regret identity in nats are proved here; no minimax theorem is claimed. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
