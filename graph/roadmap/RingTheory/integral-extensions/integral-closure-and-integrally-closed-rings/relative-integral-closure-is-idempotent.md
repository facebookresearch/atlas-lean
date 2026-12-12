# Taking integral closure twice in the same algebra

Let $B$ be a commutative algebra over a commutative ring $A$ with identity. Inside $B$, let $C$ consist of the elements integral over $A$. Then $C$ is integrally closed in $B$: the elements of $B$ that satisfy a monic equation with coefficients in $C$ are exactly the elements of $C$.

## Remarks

In the formal equality the bottom $C$-subalgebra of $B$ is the image of $C$ under inclusion, not the zero ring.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013, Chapter 10, Definition (10.30), p. 64, and Theorem (10.32), p. 65, for the relative closure in a fixed algebra.
- Mathlib: [integralClosure_idem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IsIntegralClosure/Basic.lean#L698 "integralClosure_idem").
