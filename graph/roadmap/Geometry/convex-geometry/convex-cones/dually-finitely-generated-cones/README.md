# Dually finitely generated cones

Let $M$ and $N$ be modules over a partially ordered commutative ring $R$, with $0\leq 1$, order-preserving addition and order-preserving multiplication by nonnegative scalars. Fix an $R$-bilinear pairing $p:M\times N\to R$. A pointed cone $C\subseteq N$ is dually finitely generated for $p$ when some finite set $S\subseteq M$ cuts it out: $y\in C$ exactly when $p(x,y)\geq 0$ for all $x\in S$.

## Idea

The finite data describe inequalities for membership, rather than vectors whose nonnegative combinations give the cone.

Source: Mathlib, [`PointedCone.DualFG`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Cone/DualFinite.lean#L44 "PointedCone.DualFG").

## Statements

- [A cone described by finitely many pairing inequalities](finite-pairing-inequalities.md)
- [When is a cone the dual of a finitely generated cone?](dual-of-a-finitely-generated-cone.md)
- [Double duality recovers a dually finitely generated cone](recovery-by-double-duality.md)

## Background

- [Dual cones](../dual-cones/README.md)
