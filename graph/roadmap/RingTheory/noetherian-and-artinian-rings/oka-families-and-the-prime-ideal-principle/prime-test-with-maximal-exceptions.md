# Testing an Oka family on primes when maximal exceptions exist

Let $R$ be a commutative semiring with identity and $\mathcal F$ an Oka family of ideals of $R$. Suppose that if there is any ideal outside $\mathcal F$, there exists an ideal maximal under inclusion among those outside $\mathcal F$. If every prime ideal of $R$ belongs to $\mathcal F$, then every ideal of $R$ belongs to it. The hypothesis only asks for some maximal exception if there are exceptions, not for a maximal exception above each given one.

## Sources

- T. Y. Lam and M. L. Reyes, [*A Prime Ideal Principle in Commutative Algebra*](https://www.math.uci.edu/~mreyes/oka1.pdf), *Journal of Algebra* 319 (2008), 3006–3027, §2, Prime Ideal Principle 2.4 and Supplement 2.6(3), author PDF p. 4, for the ring principle and its all-primes application under a chain upper-bound assumption. The pinned version assumes only existence of a maximal exception when the complement is nonempty, and permits semirings.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.IsOka.forall_of_forall_prime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Oka.lean#L63 "Ideal.IsOka.forall_of_forall_prime").
