# Dual cones

Let $M$ and $N$ be semimodules over a partially ordered commutative semiring $R$, with $0\leq 1$, order-preserving addition and order-preserving multiplication by nonnegative scalars. Fix an $R$-bilinear pairing $p:M\times N\to R$. The dual cone of any set $S\subseteq M$ consists of the $y\in N$ for which $p(x,y)\geq 0$ for every $x\in S$.

## Idea

Each member of the given set supplies a test on the other side of the pairing. The dual keeps the points that pass every test.

Source: Mathlib, [`PointedCone.dual`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Cone/Dual.lean#L49 "PointedCone.dual").

## Statements

- [Nonnegativity against a set under a bilinear pairing](nonnegativity-for-a-pairing.md)
- [Taking the pointed cone hull preserves the dual](dual-of-the-pointed-hull.md)
- [A set is contained in its double dual cone](inclusion-in-the-double-dual.md)

## Background

- [Pointed cones](../pointed-cones/README.md)
