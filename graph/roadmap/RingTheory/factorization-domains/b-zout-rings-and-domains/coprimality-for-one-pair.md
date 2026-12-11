# Unit common divisors and a linear combination equal to one

Let $x,y$ belong to a commutative ring $R$ with identity, and assume that the particular ideal $(x,y)$ is principal. The following are equivalent:

- Every divisor shared by $x$ and $y$ is a unit of $R$.
- There are $r,s\in R$ such that $rx+sy=1$.

There is no requirement that other two-generated ideals of $R$ be principal.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (2008), Theorem 1.8, p. 7, last assertion for integers. The pinned theorem concerns any pair generating a principal ideal in a commutative ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [isRelPrime_iff_isCoprime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PrincipalIdealDomain.lean#L212 "isRelPrime_iff_isCoprime").
