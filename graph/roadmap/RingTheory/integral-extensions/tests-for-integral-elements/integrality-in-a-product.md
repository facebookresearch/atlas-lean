# An element of a product algebra is integral exactly when both coordinates are

Let $A$ and $B$ be associative unital algebras with central scalars over the same commutative ring $R$ with identity. Equip $A\times B$ with the diagonal $R$-algebra structure. For $a\in A$ and $b\in B$, the pair $(a,b)$ is integral over $R$ if and only if $a$ and $b$ are each integral over $R$. The two coordinate equations need not use the same monic polynomial.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (10.29), p. 64, for a finite product of commutative algebras that are integral over a common base. The pinned criterion tests one pair rather than imposing integrality on the whole factors.
- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.36.8 (Tag 0CY8)](https://stacks.math.columbia.edu/tag/0CY8), for a finite product of maps of commutative rings, with the product ring as base. The pinned result has a single diagonal base and allows noncommutative target algebras.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsIntegral.pair_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IsIntegral/Basic.lean#L262 "IsIntegral.pair_iff").
