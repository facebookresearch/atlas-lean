# Pointwise algebra of maps of fixed regularity

Let $k$ be a nontrivially normed field. Let $M$ be a topological space charted on $H$, with a model with corners $I:H\to E$ in a normed $k$-space. Let $A$ be a normed unital $k$-algebra; write $i:k\to A$ for its structure map. Fix an order $n$ (a nonnegative integer, $\infty$ for smoothness, or $\omega$ for analyticity). Assume that with its identity model $A$ is a $C^n$ manifold and that its addition and multiplication are $C^n$. The maps $f:M\to A$ of class $C^n$ form a $k$-algebra. Sums, negatives and products are taken on values; zero and one are the constant functions with those values. A scalar $c$ acts by $(c\cdot f)(x)=c\cdot f(x)$, and the structure map sends $c$ to the constant function with value $i(c)$. The algebra $A$ need not be commutative.

## Idea

With matrix-valued functions, the order of the two matrices at each point still matters. Scalars behave differently: a scalar gives the same central element of the target algebra at every point. This is why the constant scalar function commutes with every such function even when two arbitrary functions do not commute.

Source: Mathlib, [`ContMDiffMap.algebra`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Algebra/SmoothFunctions.lean#L285 "ContMDiffMap.algebra").

## Statements

- [Pointwise operations and the constant scalar map](statement.md)
- [The constant scalar functions form a ring homomorphism](the-constant-scalar-functions-form-a-ring-homomo.md) — This supplies the structure map used by the pointwise algebra.

## Background

- [Bundled smooth maps](../../../smooth-maps-between-manifolds/bundled-smooth-maps/README.md)
- [Smooth monoids and smooth rings](../smooth-monoids-and-smooth-rings/README.md)

## In Mathlib

- [`ContMDiffMap.coeFnAlgHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Algebra/SmoothFunctions.lean#L293 "ContMDiffMap.coeFnAlgHom") — Forgetting the regularity witness gives an algebra homomorphism into the algebra of all functions.
