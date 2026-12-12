# Soundness of the sum-check protocol

Let $m$ be a positive integer, let $d$ be a nonnegative integer, let $\mathbb{F}$ be a finite field, let $g$ be a polynomial in $m$ variables over $\mathbb{F}$ whose degree in each variable is at most $d$, and suppose

$$
K \ne \sum_{x \in \{0,1\}^m} g(x).
$$

For every prover strategy in the sum-check protocol for this false claim, the probability that the verifier accepts is at most

$$
\frac{md}{|\mathbb{F}|},
$$

where the probability is over the verifier's independent uniform challenges in $\mathbb{F}^m$.

## Depends on

- [The sum-check protocol](sum-check-protocol.md)

## Proof depends on

- [Soundness of one sum-check round](../arthur-merlin-and-merlin-arthur-classes/one-variable-boolean-sum-check/sumcheck1-sound.md)
- [Two distinct bounded-degree polynomials agree at few points](../arthur-merlin-and-merlin-arthur-classes/one-variable-boolean-sum-check/card-agree-le.md)

## Sources

- Justin Thaler, *Proofs, Arguments, and Zero-Knowledge*, manuscript dated July 18, 2023, Section 4.1, Proposition 4.1 and its two soundness proofs, pp. 36–37.
- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, Section 8.5.2, pp. 159–160, equations (8)–(10).
