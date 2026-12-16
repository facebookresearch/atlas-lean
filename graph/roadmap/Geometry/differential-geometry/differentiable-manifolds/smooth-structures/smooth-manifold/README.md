# Smooth manifold

Let $\mathbb{k}$ be a nontrivially normed field, $I$ a model with corners on a normed $\mathbb{k}$-vector space $E$ with model space $H$, and $n\in\mathbb{N}\cup\{\infty,\omega\}$. A topological space $M$ with an atlas of charts to $H$ is a $C^n$ manifold modelled on $I$ when every change of coordinates between two charts of the atlas, read in $E$ through $I$, is $C^n$, as is its inverse, on its domain within the range of $I$. Here $n=\infty$ gives smooth manifolds and $n=\omega$ analytic ones; the model $I$ decides whether boundary and corners are allowed, and no Hausdorff, second-countability or finite-dimensionality assumption is made.

## Idea

A manifold is a space that looks locally like a model space, glued by coordinate changes of a prescribed regularity. Here that regularity is collected in a groupoid: the open partial homeomorphisms of $H$ that are $C^n$ in both directions when read in $E$. Requiring all coordinate changes of the atlas to lie in it is the classical compatibility condition, and the maximal atlas collects every chart compatible with the given ones.

Examples: $\mathbb{R}^d$ modelled on itself; the sphere with stereographic charts; the closed disc, modelled on a half-space, as a manifold with boundary. Products and disjoint unions of $C^n$ manifolds are again $C^n$ manifolds. The tangent space at a point is the model vector space $E$ itself; derivatives of maps are then computed in charts. Topological conditions such as being Hausdorff are imposed separately when a result needs them.

## Statements

- [Manifold of smoothness class n](manifold-of-smoothness-class-n.md) — the definition.
- [Groupoid of C^n coordinate changes](groupoid-of-cn-coordinate-changes.md) — the regularity that coordinate changes must have.
- [Maximal atlas of a manifold](maximal-atlas-of-a-manifold.md) — all charts compatible with the atlas.
- [Product of two manifolds](product-of-two-manifolds.md) — a first construction of new manifolds.
- [Disjoint union of two manifolds](disjoint-union-of-two-manifolds.md) — another construction of new manifolds.
- [Tangent space at a point](tangent-space-at-a-point.md) — the vector space in which derivatives at a point are taken, a copy of $E$.

## Sources

- Mathlib, [`Mathlib/Geometry/Manifold/IsManifold/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IsManifold/Basic.lean#L777 "IsManifold"), where the declarations of this card are stated.
