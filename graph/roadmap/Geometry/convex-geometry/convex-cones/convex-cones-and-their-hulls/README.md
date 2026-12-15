# Convex cones and their hulls

Let $R$ be a semiring equipped with a partial order. Let $M$ be a commutative additive monoid with a scalar multiplication $R\times M\to M$. A convex cone in $M$ is a set closed under addition of two of its members and under multiplication by strictly positive scalars. It need not contain zero or even be nonempty.

## Idea

Starting from a convex set in a vector space over an ordered field, its cone hull sweeps out the positive multiples of its points. The scale factor is strictly positive, not merely nonnegative.

Source: Mathlib, [`ConvexCone.mem_hull_of_convex`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Cone/Basic.lean#L473 "ConvexCone.mem_hull_of_convex").

## Statements

- [Closure under addition and positive scaling](closure-under-addition-and-positive-scaling.md)
- [Convex combinations in a cone](convex-combinations-in-a-cone.md)
- [The smallest convex cone containing a set](smallest-cone-containing-a-set.md)
- [Positive multiples describe the cone hull of a convex set](positive-multiples-of-a-convex-set.md)
