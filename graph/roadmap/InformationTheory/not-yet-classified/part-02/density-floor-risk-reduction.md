# Adding a density floor costs at most four in squared estimation risk

Fix a nonempty finite alphabet, a reference probability vector $u$, and a sample size $n$.
A clean sample has independent law $p$. Replace each observation independently, with chance
one half, by a new draw from $u$. The modified sample has independent law $q=(p+u)/2$.
For any real-vector estimator $g$ on modified samples, there is a single deterministic
estimator on clean samples, independent of $p$, whose expected sum of squared errors at $p$
is at most four times the risk of $g$ at $q$. Uniform $u$ gives every modified cell a floor
of half the uniform mass. Estimated vectors need not be probability laws.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §32.4, Lemma 32.18 and its proof, p. 622, use half-uniform replacement to compare minimax squared risks by a factor of four. This formalization proves the finite-alphabet, pointwise risk bound for any reference law by averaging out the replacement randomness. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
