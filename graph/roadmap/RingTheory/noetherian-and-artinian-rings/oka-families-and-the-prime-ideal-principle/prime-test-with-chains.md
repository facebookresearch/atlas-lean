# Testing an Oka family on primes using chains of exceptions

Let $R$ be a commutative semiring with identity and $\mathcal F$ an Oka family of ideals of $R$. Assume the following condition on every **nonempty** inclusion-chain $\mathcal C$ of ideals outside $\mathcal F$: if $\sup\mathcal C$ belongs to $\mathcal F$, some member of $\mathcal C$ belongs to $\mathcal F$. Here $\sup\mathcal C$ is the least ideal containing all members of the chain. Since every member of the chain is outside the family, the condition says that its supremum is outside as well. If all prime ideals belong to $\mathcal F$, then so do all ideals of $R$.

## Sources

- T. Y. Lam and M. L. Reyes, [*A Prime Ideal Principle in Commutative Algebra*](https://www.math.uci.edu/~mreyes/oka1.pdf), *Journal of Algebra* 319 (2008), 3006–3027, §2, Prime Ideal Principle Supplement 2.6(3), author PDF p. 4, for the ring case where each nonempty chain outside the family has **some** upper bound outside. The pinned result uses the chain’s supremum, not an unspecified upper bound, and works over commutative semirings.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.IsOka.forall_of_forall_prime'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Oka.lean#L70 "Ideal.IsOka.forall_of_forall_prime'").
