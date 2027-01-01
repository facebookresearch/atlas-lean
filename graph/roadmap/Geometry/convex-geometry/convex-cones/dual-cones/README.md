# Dual cones

Let $R$ be a partially ordered commutative semiring such that $0\le1$, addition preserves order, and multiplication by a nonnegative scalar preserves order. Let $M,N$ be $R$-semimodules, $p:M\times N\to R$ a bilinear pairing, and $S\subseteq M$. The dual of $S$ with respect to $p$ is the pointed cone of all $y\in N$ satisfying $p(x,y)\ge0$ for every $x\in S$. Here a pointed cone contains zero and is closed under addition and nonnegative scalar multiplication.

## Idea

Each point of $S$ supplies one inequality. Enlarging $S$ adds tests and can only shrink the dual; when $S$ is empty there are no tests at all. The pairing need not be perfect or continuous; the [closed dual cone for a continuous perfect pairing](../../../../Analysis/convex-analysis-and-variations/convex-cones-polars-and-convex-topology/dual-cones-and-farkas-lemma/the-cone-defined-by-a-pairing.md) uses additional structure. Over a partially ordered commutative ring, the duals of finite sets under a given pairing are the [dually finitely generated cones](../dually-finitely-generated-cones/finite-pairing-inequalities.md).

## Statements

- [The cone of vectors nonnegative against a set (`PointedCone.dual`)](the-cone-of-vectors-nonnegative-against-a-set.md)
- [Taking the pointed cone hull preserves the dual (`PointedCone.dual_hull`)](dual-of-the-pointed-hull.md)
- [A set is contained in its double dual cone (`PointedCone.subset_dual_dual`)](inclusion-in-the-double-dual.md)

## Background

- [Pointed convex cones](../pointed-convex-cones/README.md)
