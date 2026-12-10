# Elements with zero product and sum one are idempotent

Suppose $R$ is an associative semiring with identity, not necessarily commutative. If $a,b\in R$ satisfy $ab=0$ and $a+b=1$, then $a^2=a$ and $b^2=b$. There is no separate hypothesis on $ba$.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, (1.11), p. 5, converse for commutative rings; not stated there for arbitrary semirings.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [IsIdempotentElem.of_mul_add](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Idempotent.lean#L67 "IsIdempotentElem.of_mul_add").
