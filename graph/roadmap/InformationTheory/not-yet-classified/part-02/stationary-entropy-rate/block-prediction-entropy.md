# One-step conditional entropy

For the law of a discrete block of length $n + 1$, this is
$H(X_{n + 1}\mid X_1,\ldots,X_n)$ in bits: average the negative base-two logarithm of the last
symbol's conditional probability given its prefix. A zero-mass atom contributes zero, and the
empty prefix for $n=0$ gives the one-symbol entropy.

## Sources

- Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication version of August 16, 2024, Definition 1.3 and §6.3, Theorem 6.3.
