# Field automorphisms and automorphisms of the integral closure

Let $A$ be an integral domain with fraction field $K$, and let $L/K$ be an algebraic field extension. Fix a commutative $A$-algebra $B$ and an embedding $B\hookrightarrow L$ whose composite with $A\to B$ equals $A\to K\to L$. Its image is required to be the integral closure of $A$ in $L$.

Every field automorphism of $L$ that fixes $K$ restricts to an $A$-algebra automorphism of $B$. Restriction and lifting are inverse group isomorphisms between

$$\operatorname{Aut}_{K}(L)\quad\text{and}\quad\operatorname{Aut}_{A\text{-alg}}(B),$$

with composition as group law. No normality, separability or finite-degree assumption is made on $L/K$.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [galRestrict](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IntegralRestrict.lean#L180 "galRestrict").
