# Lie bracket of vector fields

Let $M$ be a space with an atlas modelled, through a model with corners $I$, on a normed space $E$ over a nontrivially normed field $\mathbb{K}$; no smoothness of the transition maps is needed. For two vector fields $V$ and $W$ on $M$, with no regularity assumed, the Lie bracket $[V,W]$ is the vector field whose value at $x_0$ is computed in the extended chart $\varphi$ at $x_0$: transport $V$ and $W$ to the model space $E$, form there $D\widetilde W\,\widetilde V-D\widetilde V\,\widetilde W$ at $\varphi(x_0)$, with derivatives taken within the range of $I$, and bring the result back to $T_{x_0}M$ by the inverse of the derivative of $\varphi$. A linear map without a continuous linear inverse is given the inverse $0$.

## Idea

On an open subset of $\mathbb{R}^n$, the bracket of two vector fields is $[V,W]=DW\cdot V-DV\cdot W$. Acting on functions, it is the commutator $V(Wg)-W(Vg)$: the second derivatives cancel, so the commutator of two first-order operators is again first order, and hence a vector field. For example, on $\mathbb{R}^2$ the fields $\partial_x$ and $x\,\partial_y$ have bracket $[\partial_x,x\,\partial_y]=\partial_y$.

On a manifold, the bracket is computed in a chart. For smooth enough fields the result does not depend on the chart, because the bracket is natural: pulling fields back along a smooth map and then bracketing gives the same as bracketing and then pulling back. The bracket is antisymmetric and satisfies the Jacobi identity, which make the smooth vector fields on a smooth real or complex manifold a Lie algebra; it also measures how far the flows of $V$ and $W$ fail to commute.

## Statements

- [Lie bracket of two vector fields](lie-bracket-of-two-vector-fields.md) — the definition.
- [Antisymmetry of the Lie bracket](antisymmetry-of-the-lie-bracket.md) — $[V,W]=-[W,V]$, with no assumptions.
- [Jacobi identity for the Lie bracket](jacobi-identity-for-the-lie-bracket.md) — the Lie algebra identity, for $C^2$ fields on a $C^3$ manifold (analytic ones over fields other than $\mathbb{R}$ and $\mathbb{C}$).
- [Pullback of a vector field](pullback-of-a-vector-field.md) — the transport of fields used in the definition and in naturality.
- [Pullback preserves the Lie bracket](pullback-preserves-the-lie-bracket.md) — naturality of the bracket.

## Sources

- Mathlib, [Mathlib/Geometry/Manifold/VectorField/LieBracket.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorField/LieBracket.lean#L69 "VectorField.mlieBracket"), for the definition and these identities.
