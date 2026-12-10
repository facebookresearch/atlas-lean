# The least prime containing a primary ideal

Let $Q$ be a primary ideal in a commutative ring $A$ with identity. Among the prime ideals
of $A$ that contain $Q$ there is a least one under inclusion: it is $\sqrt Q$. In particular,
$\sqrt Q$ is itself prime, not just contained in each of the primes above $Q$.

## Remarks

For a primary ideal $Q$ of a commutative semiring with identity,
[Ideal.minimalPrimes_eq_subsingleton](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/MinimalPrime/Basic.lean#L131 "Ideal.minimalPrimes_eq_subsingleton") describes the minimal primes over $Q$ as the singleton $\{\sqrt Q\}$.
This is equivalent to the least-prime formulation: every prime above $Q$ contains a minimal
prime above $Q$ ([Ideal.exists_minimalPrimes_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/MinimalPrime/Basic.lean#L72 "Ideal.exists_minimalPrimes_le")), so each contains $\sqrt Q$.
Conversely, a least prime is the only minimal one.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (March 23, 2020), Proposition 19.2, p. 89.
