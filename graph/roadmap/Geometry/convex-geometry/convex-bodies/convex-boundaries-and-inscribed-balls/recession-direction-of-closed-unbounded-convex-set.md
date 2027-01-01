# A closed unbounded convex set has a recession direction

Let $C\subseteq\mathbb R^3$ be nonempty, closed, unbounded and convex. There exists a unit vector $e$ such that $x+te\in C$ for every $x\in C$ and every $t\ge 0$.

## Depends on

- [Convexity as a condition on the whole set](../../convex-set.md)

## Proof depends on

- [Directions visible at arbitrarily large scales](../../../../Analysis/convex-analysis-and-variations/convex-cones-polars-and-convex-topology/asymptotic-cones-of-sets/directions-visible-at-arbitrarily-large-scales.md): the asymptotic cone of a set.
- In a finite-dimensional real normed space, a set is unbounded exactly when its asymptotic cone contains a nonzero vector (Mathlib, `not_bounded_iff_exists_ne_zero_mem_asymptoticCone`).
- If $v$ lies in the asymptotic cone of a closed convex set $C$, then $p+cv\in C$ for every $p\in C$ and every $c\ge0$ (Mathlib, `Convex.smul_vadd_mem_of_isClosed_of_mem_asymptoticCone`).
- A nonzero vector divided by its norm has norm $1$ (Mathlib, `norm_smul_inv_norm`).
- For the ray membership: $c=t/\|v\|\ge0$ since norms, inverses of nonnegative reals and products of nonnegative reals are nonnegative (Mathlib, `norm_nonneg`, `inv_nonneg`, `mul_nonneg`), $c\cdot v=t\cdot(v/\|v\|)$ by associativity of scalar multiplication (Mathlib, `smul_smul`), and $cv+p=p+te$ by translating the affine action into vector addition (Mathlib, `vadd_eq_add`, `add_comm`).

## Expansion

- Formalize the existence of a recession direction for a closed unbounded convex set.

## Related topics

- [A ray direction propagates throughout a closed convex set](ray-direction-propagates-in-closed-convex-set.md): the propagation step, which the Mathlib result above contains.

## Sources

The theorem is derived here. The reference is for a strictly convex region bounded by a noncompact smooth surface.

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), arXiv:2012.11814v7, §12D, Exercise 12.17(a), pp. 108–109, with its semisolution, p. 197 (not read; unverified).
