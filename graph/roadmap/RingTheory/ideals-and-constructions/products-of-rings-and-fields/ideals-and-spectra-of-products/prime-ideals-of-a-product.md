# Prime left ideals in a product of two semirings

Let $R$ and $S$ be associative unital semirings and $J$ a left ideal of $R\times S$. In this statement, a left ideal $P$ is called prime if it is proper and $xy\in P$ forces $x\in P$ or $y\in P$ for every pair $x,y$ in the ambient semiring. Then $J$ is prime if and only if at least one of the following holds:

1. $J=P\times S$ for a prime left ideal $P$ of $R$;
2. $J=R\times Q$ for a prime left ideal $Q$ of $S$.

Neither semiring is required to be commutative, and primeness uses the elementwise condition above, not a condition on products of two-sided ideals.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Exercise (2.11), p. 8, and solution p. 165, for commutative rings; the noncommutative semiring formulation uses the specified notion of a prime left ideal.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Ideal.ideal_prod_prime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Prod.lean#L188 "Ideal.ideal_prod_prime"), [Ideal.IsPrime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Prime.lean#L40 "Ideal.IsPrime").
