# The Möbius function multiplies on relatively prime pairs

Let $A$ be a commutative monoid with zero and unique factorization. Write $\mu_A$ for its integer-valued Möbius function. If $a,b\in A$ are relatively prime, then

$$\mu_A(ab)=\mu_A(a)\,\mu_A(b).$$

Two elements are relatively prime here when every common divisor is a unit. There is no nonzero assumption on $a$ or $b$; relative primality is the hypothesis on the pair.

## Sources

- NIST, *Digital Library of Mathematical Functions*, release 1.2.8 (15 September 2026), [§27.3, opening paragraph and (27.3.1)](https://dlmf.nist.gov/27.3#E1), for multiplicativity of the classical Möbius function on coprime positive integers. The general factorial-monoid assertion is Mathlib’s.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsRelPrime.moebius_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/UniqueFactorizationDomain/Moebius.lean#L69 "IsRelPrime.moebius_mul").
