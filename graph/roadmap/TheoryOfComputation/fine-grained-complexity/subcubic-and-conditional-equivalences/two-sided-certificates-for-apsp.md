# Two-sided certificates for all-pairs shortest paths

Let $G$ be a directed graph on $n$ vertices with polynomially bounded integer edge weights and no negative cycle. Write $D$ for its full distance matrix, with $+\infty$ for unreachable pairs and zero on the diagonal. Let $\omega$ denote the square matrix multiplication exponent over the rationals.

Carmosino et al. (ITCS 2016, §§1 and 5) state that there are nondeterministic certificates for the entire APSP answer $D$ in time

$$
O\!\left(n^{2+(6+\omega)/9+o(1)}\right).
$$

**Derived here:** For a proposed matrix of distances, both equality to $D$ and inequality to $D$ admit nondeterministic algorithms within this bound. The entries use logarithmically many bits, including a tag for infinity.

## Depends on

- [The integer 3SUM and APSP problems](../fine-grained-hypotheses/the-3sum-apsp-and-orthogonal-vectors-hypotheses.md)
- [Nondeterministic certificates for oracle answers](certifying-oracle-answers.md)
- [Rectangular circuit exponent at aspect one](../../algebraic-complexity/arithmetic-circuits-for-matrix-multiplication/rectangular-circuit-exponent.md)

## Proof depends on

- [The word-RAM model](../fine-grained-hypotheses/the-word-ram-model.md)

## Expansion

- Certificates for the full distance matrix, including unreachable pairs.
- Arithmetic cost bound for distance-matrix verification.

## Sources

- M. L. Carmosino, J. Gao, R. Impagliazzo, I. Mihajlin, R. Paturi, and S. Schneider, "Nondeterministic extensions of the strong exponential time hypothesis and consequences for non-reducibility", *Proceedings of the 7th ACM Conference on Innovations in Theoretical Computer Science (ITCS)*, pp. 261–270, 2016, Section 1 and Section 5, [https://doi.org/10.1145/2840728.2840746](https://doi.org/10.1145/2840728.2840746).
