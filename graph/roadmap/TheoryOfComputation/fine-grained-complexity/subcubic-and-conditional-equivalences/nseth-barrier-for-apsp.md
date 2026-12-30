# The NSETH barrier for all-pairs shortest paths

Let $\omega$ be the square matrix multiplication exponent over the rationals. Carmosino et al. (ITCS 2016, §§1 and 5) state that under NSETH, for every $\gamma>0$ there is no deterministic or zero-error fine-grained $(2^n,b)$-reduction from CNF-SAT on $n$ variables to APSP at scale

$$
b(s)=s^{2+(6+\omega)/9+\gamma}.
$$

Here $s$ counts vertices of a directed graph with polynomially bounded integer weights and no negative cycle. The oracle returns all distances, including $+\infty$ for unreachable pairs.

## Remarks

The source's claims beyond the statement above.

[Carmosino et al. (ITCS 2016, §§1 and 5)][carmosino2016nondeterministic] include the cubic scale $b(s)=s^3$ in the exclusion; the relevant [strict bound on the exponent](../../algebraic-complexity/matrix-multiplication-exponent/strassen1969-upper.md) is $\omega<3$.

## Depends on

- [The nondeterministic strong exponential time hypothesis](nondeterministic-strong-exponential-time-hypothesis.md)
- [Fine-grained reductions with zero error](zero-error-fine-grained-reductions.md)
- [The integer 3SUM and APSP problems](../fine-grained-hypotheses/the-3sum-apsp-and-orthogonal-vectors-hypotheses.md)
- [Rectangular circuit exponent at aspect one](../../algebraic-complexity/arithmetic-circuits-for-matrix-multiplication/rectangular-circuit-exponent.md)

## Proof depends on

- [The NSETH barrier for certifiable oracles](nseth-barrier-for-certifiable-oracles.md)
- [Two-sided certificates for all-pairs shortest paths](two-sided-certificates-for-apsp.md)

## Expansion

- Fixed exponent saving for APSP verification at every $\gamma>0$, including the $o(1)$ term.
- Positivity of the exponent gap at the cubic scale.

## Sources

- M. L. Carmosino, J. Gao, R. Impagliazzo, I. Mihajlin, R. Paturi, and S. Schneider, "Nondeterministic extensions of the strong exponential time hypothesis and consequences for non-reducibility", *Proceedings of the 7th ACM Conference on Innovations in Theoretical Computer Science (ITCS)*, pp. 261–270, 2016, Section 1 and Section 5, [https://doi.org/10.1145/2840728.2840746](https://doi.org/10.1145/2840728.2840746).

[carmosino2016nondeterministic]: https://doi.org/10.1145/2840728.2840746
