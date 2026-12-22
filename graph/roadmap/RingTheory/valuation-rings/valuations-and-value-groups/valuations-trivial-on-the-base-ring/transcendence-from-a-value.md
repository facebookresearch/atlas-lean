# A nonzero element of value different from one is transcendental over the base

Let $A$ be a commutative ring with identity, $K$ a field with an $A$-algebra structure, and $v$ a multiplicative nonarchimedean valuation of $K$ in a linearly ordered commutative group with zero. Suppose the image of each nonzero element of $A$ has value one. If $y\in K$ is nonzero and $v(y)\ne1$, then $y$ is transcendental over $A$: no nonzero polynomial in $A[X]$ vanishes at $y$.

The value of $y$ may be below or above one. Nonvanishing of $y$ is a separate hypothesis.

## Sources

- Peter Stevenhagen, [*Local Fields*](https://websites.math.leidenuniv.nl/algebra/localfields.pdf), Universiteit Leiden, version of 23 September 2026, §1, Exercise 8, p. 18, for triviality on an algebraic field extension when the restriction to the ground field is trivial. The pinned implication allows a commutative base ring and an ordered-group-valued valuation.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Valuation.transcendental_of_ne_one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/IsTrivialOn.lean#L74 "Valuation.transcendental_of_ne_one").
