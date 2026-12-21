# The NSETH barrier for 3SUM

Carmosino et al. (ITCS 2016, §§1 and 5) state that under NSETH, for every $\gamma>0$ there is no deterministic or zero-error fine-grained $(2^n,b)$-reduction from CNF-SAT on $n$ variables to integer 3SUM at scale $b(s)=s^{3/2+\gamma}$. Here $s$ is the number of elements in the input set, the integers have polynomially bounded magnitude, and the three summands need not be distinct.

## Depends on

- [The nondeterministic strong exponential time hypothesis](nondeterministic-strong-exponential-time-hypothesis.md)
- [Fine-grained reductions with zero error](zero-error-fine-grained-reductions.md)
- [The integer 3SUM and APSP problems](../fine-grained-hypotheses/the-3sum-apsp-and-orthogonal-vectors-hypotheses.md)

## Proof depends on

- [The NSETH barrier for certifiable oracles](nseth-barrier-for-certifiable-oracles.md)
- [Two-sided certificates for integer 3SUM](two-sided-certificates-for-3sum.md)

## Expansion

- Fixed exponent saving for 3SUM verification at scale $s^{3/2+\gamma}$, including polylogarithmic costs.

## Sources

- M. L. Carmosino, J. Gao, R. Impagliazzo, I. Mihajlin, R. Paturi, and S. Schneider, "Nondeterministic extensions of the strong exponential time hypothesis and consequences for non-reducibility", *Proceedings of the 7th ACM Conference on Innovations in Theoretical Computer Science (ITCS)*, pp. 261–270, 2016, Section 1 and Section 5, [https://doi.org/10.1145/2840728.2840746](https://doi.org/10.1145/2840728.2840746).
