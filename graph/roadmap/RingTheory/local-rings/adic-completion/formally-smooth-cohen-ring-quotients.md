# Formal smoothness of quotients of a Cohen ring

Let $p > 0$ be a [prime number](../../../NumberTheory/primes-primality/prime-number.md).
Let $\Lambda$ be a [Cohen ring](cohen-ring.md) whose
[residue field](../local-rings-and-residue-fields/residue-field-local-ring.md) has characteristic $p$.
For every integer $n \geq 1$, the ring map between the
[quotient rings](../../commutative-rings/quotient-ring.md)

$$
\mathbf{Z}/p^n\mathbf{Z} \to \Lambda/p^n\Lambda
$$

is formally smooth.

## Depends on

- [Prime number](../../../NumberTheory/primes-primality/prime-number.md)
- [Cohen ring](cohen-ring.md)
- [Residue field of a local ring](../local-rings-and-residue-fields/residue-field-local-ring.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md)

## Proof depends on

- Characterization of separable field extensions (Stacks, Tag 0322), for $n = 1$.
- Lifting formal smoothness for a flat ring map across a square-zero ideal in the base (Stacks, Tag 031L).
- Induction on $n$ (Stacks, Tag 0329, proof).

## Expansion

- Define formally smooth ring maps (Stacks, Tag 00TI).
- State and prove the characterization of separable field extensions used for $n = 1$ (Stacks, Tag 0322).
- State and prove lifting formal smoothness for a flat ring map across a square-zero ideal in the base (Stacks, Tag 031L).
- Establish the flatness hypothesis in the application of Stacks, Tag 031L, in the proof of Stacks, Tag 0329.
- Carry out the induction on $n$ using Stacks, Tag 031L, for the map $\mathbf{Z}/p^{n+1}\mathbf{Z} \to \Lambda/p^{n+1}\Lambda$
  and the ideal $I = (p^n) \subset \mathbf{Z}/p^{n+1}\mathbf{Z}$ (Stacks, Tag 0329, proof).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.160 (The Cohen structure theorem),
  Tag 0329 with its proof, <https://stacks.math.columbia.edu/tag/0329>.
- The Stacks Project, version a04446e (28 July 2026), characterization of separable field extensions,
  Tag 0322, <https://stacks.math.columbia.edu/tag/0322>.
- The Stacks Project, version a04446e (28 July 2026), lifting formal smoothness,
  Tag 031L, <https://stacks.math.columbia.edu/tag/031L>.
- The Stacks Project, version a04446e (28 July 2026), definition of formally smooth ring maps,
  Tag 00TI, <https://stacks.math.columbia.edu/tag/00TI>.
