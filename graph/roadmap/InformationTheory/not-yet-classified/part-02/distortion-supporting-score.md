# Posterior log scores certify rate-distortion optimality

Fix a strictly positive source law $p$ on a finite nonempty alphabet and a finite
reconstruction alphabet, a real distortion table and an expected-distortion budget. Let $J$
be a strictly positive feasible joint law with input marginal $p$. It minimizes mutual
information over feasible joint laws exactly when every such law $K$ gives expected score
at least $I(J)$ to $\log(J(x\mid y)/p_x)$. Feasible competitors may have zero masses;
information is measured in nats. The supporting-score comparison also holds when all
competitors have the same unnormalized positive input marginal.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §26.2, Theorem 26.4, (26.6), pp. 512–513, gives the supporting-score criterion for probability laws. With a strictly positive finite candidate its domination and finiteness conditions hold. This formalization also proves the comparison for a common unnormalized input marginal. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
