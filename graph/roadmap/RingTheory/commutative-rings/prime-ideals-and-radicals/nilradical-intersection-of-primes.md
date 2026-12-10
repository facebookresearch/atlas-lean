# The nilradical of a commutative ring is the intersection of its prime ideals

Let $R$ be a commutative ring with identity. The [nilradical](nilradical.md) of $R$, the set of its nilpotent elements, is equal to the intersection of all [prime ideals](prime-ideal.md) of $R$.

## Depends on

- [Nilradical of a commutative ring](nilradical.md)
- [Prime ideal of a commutative ring](prime-ideal.md)

## Proof depends on

- [The radical of an ideal is the intersection of the prime ideals containing it](../products-and-powers-of-ideals/radical-intersection-primes.md)

## Remarks

- This is the case of the zero ideal of [The radical of an ideal is the intersection of the prime ideals containing it](../products-and-powers-of-ideals/radical-intersection-primes.md).
- Mathlib proves it for commutative semirings: [nilradical_eq_sInf](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Nilpotent/Lemmas.lean#L53 "nilradical_eq_sInf").

## Sources

- J. S. Milne, *A Primer of Commutative Algebra*, version 4.03, 2020, https://www.jmilne.org/math/xnotes/CA.pdf, Section 2, Proposition 2.5, second sentence, p. 6.
