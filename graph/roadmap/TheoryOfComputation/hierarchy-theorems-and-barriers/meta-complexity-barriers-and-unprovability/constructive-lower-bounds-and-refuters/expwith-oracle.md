# Exponential time with an oracle

For a Boolean oracle $O$ on bitstrings, the class
$\mathrm{EXP}^O$ consists of the decision problems $L$ decided by a polynomial-time
next-query function and a polynomial-time final-decision function with exponentially many
adaptive oracle queries: there are polynomials $p$ and $q$ such that, for every bitstring $x$,
$L(x)$ is true exactly when the `evalOracle` computation with query-length cap $2^{q(|x|)}$
and $2^{p(|x|)}$ queries to $O$ from the empty history returns true. This is the
exponential-query analogue of the repository's polynomial-time oracle class `PWithOracle`.
