# The derivative is a unit at an admissible root

Let $(f,g)$ be a standard étale pair over a commutative ring $R$ with identity, and let $S$ be a commutative unital $R$-algebra. If $x\in S$ satisfies $f(x)=0$ and $g(x)\in S^\times$, then $f'(x)\in S^\times$. In particular the condition on the derivative is invertibility in $S$, not merely nonvanishing.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 10.144.1, Tag 00UB](https://stacks.math.columbia.edu/tag/00UB), for invertibility of the derivative in the universal localized quotient. The declaration states the unit test after evaluation in an arbitrary target algebra.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [StandardEtalePair.HasMap.isUnit_derivative_f](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Etale/StandardEtale.lean#L90 "StandardEtalePair.HasMap.isUnit_derivative_f").
