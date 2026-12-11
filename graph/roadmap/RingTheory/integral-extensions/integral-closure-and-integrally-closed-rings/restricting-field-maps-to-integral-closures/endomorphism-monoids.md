# Field and integral-closure endomorphisms under composition

Let $A$ be an integral domain with fraction field $K$, and let $L/K$ be an algebraic field extension. Fix a commutative $A$-algebra $B$ and an embedding $B\hookrightarrow L$ whose composite with $A\to B$ equals $A\to K\to L$. Its image is required to be the integral closure of $A$ in $L$.

Restriction gives an isomorphism of monoids

$$\operatorname{End}_{K\text{-alg}}(L)\;\simeq\;\operatorname{End}_{A\text{-alg}}(B).$$

The operations on both sides are composition, not pointwise multiplication. The forward map restricts a field endomorphism to integral elements; its inverse lifts an $A$-algebra endomorphism of $B$ to $L$ using the nonzero elements of $A$ as denominators.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [galRestrictHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IntegralRestrict.lean#L161 "galRestrictHom").
