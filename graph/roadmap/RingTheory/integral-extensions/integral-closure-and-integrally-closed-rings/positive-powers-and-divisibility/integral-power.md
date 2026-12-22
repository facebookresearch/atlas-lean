# An integral positive power detects membership in a relatively integrally closed base

Let $\iota:R\to A$ make $A$ a commutative algebra over a commutative ring $R$, both with identity. Suppose $R$ is integrally closed in $A$: the map $\iota$ is injective and its image consists of the elements of $A$ integral over $R$.

Let $x\in A$ and $n\ge 1$ be an integer. If $x^n$ satisfies a monic polynomial equation over $R$, then $x=\iota(r)$ for some $r\in R$. The ambient algebra need not be a domain, and the hypothesis is on one positive power.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, §(10.21), p. 63, Theorem (10.27) and Definition (10.30), p. 64, for integrality, its tower law and integral closedness in a specified algebra. The test using one positive power is the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IntegrallyClosed.lean#L181 "IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow").
