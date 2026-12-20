# Nonnegative factors for a private-coin acceptance table

Consider a binary communication tree with arbitrary row inputs, finitely many column inputs,
and two finite private seed sets. The seeds are drawn independently and uniformly. Its
acceptance table has a nonnegative real factorization with at most $2^d$ intermediate
indices, where $d$ is worst-case tree depth. In particular the ordinary real matrix rank is
at most $2^d$. The entries are successive seed averages of the acceptance indicator; if a
seed set is empty that average is zero.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644). Y. Faenza, S. Fiorini, R. Grappe and H. R. Tiwary, [*Extended formulations, nonnegative factorizations, and randomized communication protocols*](https://arxiv.org/abs/1105.4127v3), May 2013, Theorem 2, p. 7, bounds the nonnegative rank of a finite matrix computed in expectation by two to the protocol-cost power. Here the output is an acceptance bit, the private seeds are finite and independent, and the construction also permits arbitrary row input types. The stated factorization and ordinary rank bound are proved here.
