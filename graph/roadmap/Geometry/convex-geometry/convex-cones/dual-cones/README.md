# Dual cones

Let $R$ be a partially ordered commutative semiring such that $0\le1$, addition preserves order, and multiplication by a nonnegative scalar preserves order. Let $M,N$ be $R$-semimodules, $p:M\times N\to R$ a bilinear pairing, and $S\subseteq M$. The dual of $S$ with respect to $p$ is the pointed cone of all $y\in N$ satisfying $p(x,y)\ge0$ for every $x\in S$. Here a pointed cone contains zero and is closed under addition and nonnegative scalar multiplication.

## Idea

Each point of $S$ supplies one inequality. Enlarging $S$ adds tests and can only shrink the dual; when $S$ is empty there are no tests at all. The pairing need not be perfect or continuous; the [closed dual cone for a continuous perfect pairing](../../../../Analysis/convex-analysis-and-variations/convex-cones-polars-and-convex-topology/dual-cones-and-farkas-lemma/the-cone-defined-by-a-pairing.md) uses additional structure.

## Statements

- [The cone of vectors nonnegative against a set (`PointedCone.dual`)](the-cone-of-vectors-nonnegative-against-a-set.md)

## In Mathlib

- [Over a partially ordered commutative ring, a cone is dually finitely generated when it is the dual of a finite set under the given pairing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Cone/DualFinite.lean#L44 "PointedCone.DualFG")
