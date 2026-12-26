# The square of a ring map and its induced map on quotients commutes

Let $f:R\to S$ be a unital homomorphism of rings with identity, not necessarily commutative. Let $I$ and $K$ be two-sided ideals of $R$ and $S$, respectively, with $I\subseteq f^{-1}(K)$. Write $q_I:R\to R/I$ and $q_K:S\to S/K$ for the quotient maps. The induced homomorphism $\bar f:R/I\to S/K$, given by $r+I\mapsto f(r)+K$, satisfies

$$
\bar f\circ q_I=q_K\circ f.
$$

The containment need not be equality, and neither ideal need be proper.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.quotientMap and Ideal.quotientMap_mk](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/Operations.lean#L602-L616) and [Ideal.quotientMap_comp_mk](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/Operations.lean#L624-L627).
