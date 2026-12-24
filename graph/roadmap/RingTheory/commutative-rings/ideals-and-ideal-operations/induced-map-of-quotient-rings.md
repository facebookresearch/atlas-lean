# The map of quotient rings induced by a ring homomorphism

Let $R$ and $S$ be rings with identity, not necessarily commutative, and let $I$ and $J$ be two-sided ideals of $R$ and $S$, respectively. A unital ring homomorphism $f:R\to S$ with $I\subseteq f^{-1}(J)$ induces a unital ring homomorphism

$$
R/I\longrightarrow S/J,\qquad x+I\longmapsto f(x)+J.
$$

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Ideal.quotientMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/Operations.lean#L607 "Ideal.quotientMap") and [`Ideal.quotientMap_mk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/Operations.lean#L613 "Ideal.quotientMap_mk").
