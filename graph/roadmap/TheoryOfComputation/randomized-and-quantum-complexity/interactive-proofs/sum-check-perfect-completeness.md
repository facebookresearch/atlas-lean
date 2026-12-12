# Perfect completeness of the sum-check protocol

Let $m$ be a positive integer, let $d$ be a nonnegative integer, let $\mathbb{F}$ be a finite field, let $g$ be a polynomial in $m$ variables over $\mathbb{F}$ whose degree in each variable is at most $d$, and suppose

$$
K = \sum_{x \in \{0,1\}^m} g(x).
$$

In the sum-check protocol for this claim, the honest prover sends the prescribed partial-sum polynomial in every round. The verifier then accepts for every sequence of challenges in $\mathbb{F}^m$. Thus the protocol has completeness error zero.

## Depends on

- [The sum-check protocol](sum-check-protocol.md)

## Proof depends on

- [Sum-check round completeness](../arthur-merlin-and-merlin-arthur-classes/one-variable-boolean-sum-check/sumcheck1-complete.md)

## Sources

- Justin Thaler, *Proofs, Arguments, and Zero-Knowledge*, manuscript dated July 18, 2023, Section 4.1, Proposition 4.1 and its completeness proof, p. 36.
- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, Section 8.5.2, pp. 159–160.
