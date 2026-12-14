# Left ideals in a product of two semirings

Let $R$ and $S$ be associative unital semirings, not necessarily commutative. A left ideal here is an additive submonoid closed under multiplication on the left by arbitrary elements. The map from left ideals of $R\times S$ to pairs of left ideals,

$$
J\longmapsto\bigl(\pi_R(J),\pi_S(J)\bigr),
$$

is an order isomorphism for inclusion, with pairs ordered componentwise. Here $\pi_R$ and $\pi_S$ are the two coordinate projections. The inverse sends $(U,V)$ to $U\times V=\{(x,y):x\in U,\ y\in V\}$.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Exercise (1.16), p. 5, first assertion and solution p. 164: ideals of a product of two commutative rings; the semiring and order-isomorphism formulation is the pinned declaration.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Ideal.idealProdEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Prod.lean#L101 "Ideal.idealProdEquiv").
