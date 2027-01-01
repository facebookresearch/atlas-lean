# Exact threshold comparison for algebraic exponential sums

Encode each complex algebraic number $z$ by its monic minimal polynomial over $\mathbb Q$ and an open disk whose center has rational real and imaginary parts and whose radius is positive and rational. The disk must contain $z$ and no other root of that polynomial. Suppose subroutines on these finite encodings test equality, return an encoding of the sum of two encoded numbers, and, given an encoded $z$ and a positive integer $n$, return closed rational intervals of width at most $2^{-n}$ enclosing each of the real and imaginary parts of both $z$ and $\exp(z)$. Using these subroutines, there is a single algorithm that takes a nonnegative integer $m$, encoded complex algebraic coefficients $\alpha_i$ and exponents $\lambda_i$ for $1\le i\le m$, and a rational threshold $c$. On every valid input for which $p=\sum_{i=1}^m\alpha_i\exp(\lambda_i)$ is real, the algorithm halts and returns which of $p<c$, $p=c$, or $p>c$ holds. The empty sum is zero, and exponents need not be distinct.

## Depends on

None.

## Proof depends on

- [Lindemann–Weierstrass nonvanishing for exponential sums](../../NumberTheory/diophantine-approximation/transcendence-irrationality/lindemann-weierstrass-theorem/lindemann-weierstrass-2.md)

## Sources

- M. Xu, J. Mei, J. Guan, Y. Deng, and N. Yu, "Checking continuous stochastic logic against quantum continuous-time Markov chains", Logical Methods in Computer Science 21(4) (2025), doi:10.46298/LMCS-21(4:22)2025, §2.3, pp. 22:8–22:9 (algebraic-number encoding and sign comparison), and the final paragraph of the proof of Theorem 4.5, p. 22:20.
