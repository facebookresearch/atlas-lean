# The complement of an idempotent

Let $R$ be a unital ring whose multiplication need not be associative or commutative. For any idempotent $e\in R$, the element $1-e$ is also idempotent:

$$
(1-e)(1-e)=1-e.
$$

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, (1.11), p. 5, assertion about the complementary idempotent in a commutative associative ring; the more general ring hypotheses are Mathlib’s.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [IsIdempotentElem.one_sub](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Idempotent.lean#L31 "IsIdempotentElem.one_sub").
