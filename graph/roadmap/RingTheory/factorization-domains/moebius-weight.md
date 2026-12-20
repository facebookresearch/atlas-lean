# The Möbius function on a unique factorization monoid

Let $A$ be a commutative monoid with zero and unique factorization. An element $a$ is squarefree if $x^2\mid a$ implies that $x$ is a unit. Write $\ell(a)$ for the size of the multiset of prime factors, counted with repetition and up to unit factors; for the definition the chosen multiset at zero is empty. The Möbius function is the integer-valued function

$$\mu_A(a)=\begin{cases}(-1)^{\ell(a)} & \text{if }a\text{ is squarefree},\\0 & \text{otherwise}.\end{cases}$$

The test for squarefreeness comes first: the empty multiset chosen at zero does not on its own determine the value there.

## Related result

- [Möbius function](../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)

## Sources

- NIST, *Digital Library of Mathematical Functions*, release 1.2.8 (15 September 2026), [Eq. (27.2.12)](https://dlmf.nist.gov/27.2.E12), for the classical formula on positive integers only.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [UniqueFactorizationMonoid.moebius](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/UniqueFactorizationDomain/Moebius.lean#L36 "UniqueFactorizationMonoid.moebius").
