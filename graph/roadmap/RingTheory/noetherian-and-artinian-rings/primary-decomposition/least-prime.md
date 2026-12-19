# The least prime containing a primary ideal

Let $Q$ be a [primary ideal](primary-ideal.md) in a commutative ring $A$ with identity. Among the [prime ideals](../../../Algebra/associative-algebras/jacobson-s-commutativity-theorem/is-prime-ideal.md)
of $A$ that contain $Q$ there is a least one under inclusion: it is the [radical](../../commutative-rings/products-and-powers-of-ideals/radical-of-ideal.md) $\sqrt Q$. In particular,
$\sqrt Q$ is itself prime, not just contained in each of the primes above $Q$.

## Remarks

For a primary ideal $Q$ of a commutative semiring with identity,
[Ideal.minimalPrimes_eq_subsingleton](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/MinimalPrime/Basic.lean#L131 "Ideal.minimalPrimes_eq_subsingleton") describes the minimal primes over $Q$ as the singleton $\{\sqrt Q\}$.
[Ideal.isPrime_radical](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/IsPrimary.lean#L45 "Ideal.isPrime_radical") states that the radical of a primary ideal of a commutative semiring with identity is prime.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03, Proposition 19.2, p. 89.
