# Lie algebra of a Lie group

Let $G$ be a group with a topology and charts in a topological space $H$, and let $I$ be a model with corners from $H$ into a normed space $E$ over a nontrivially normed field $\mathbb{k}$. The underlying vector space of the Lie algebra is $T_1G$, the tangent space at the identity $1$.

To form the bracket of two vectors $v,w\in T_1G$, first extend each to a vector field using left translations: for $L_g(h)=gh$, put $X_v(g)=D(L_g)_1(v)$. Then $[v,w]=[X_v,X_w](1)$. Suppose $E$ is complete and $G$ is a Lie group of class $C^3$ when $\mathbb{k}$ is isometrically isomorphic as a field to $\mathbb{R}$ or $\mathbb{C}$, and analytic otherwise. Under these hypotheses, this bracket makes $T_1G$ a Lie algebra over $\mathbb{k}$.

## Idea

The bracket can be pictured as one arrow at the identity or as a field of arrows on the group. Under the Lie algebra hypotheses above, the arrow at $1$ determines the whole bracket field: the derivative of left translation by $g$ carries it to the arrow at $g$.

Source: Mathlib, [the bracket of the two translated fields](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/GroupLieAlgebra.lean#L214 "mulInvariantVector_mlieBracket").

## Statements

- [The Lie algebra as the tangent space at the identity](tangent-space-at-the-identity.md)
- [Vector field obtained by differentiating left translations](left-invariant-vector-field-of-a-vector.md)
- [The bracket of left-invariant fields is determined at the identity](bracket-of-left-invariant-fields.md)
- [Lie algebra structure on the tangent space at the identity](lie-algebra-structure-at-the-identity.md)

## In Mathlib

- [Formula for the bracket at the identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/GroupLieAlgebra.lean#L97 "GroupLieAlgebra.bracket_def").
- [Pulling back $X_v$ by a left translation leaves it unchanged](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/GroupLieAlgebra.lean#L122 "mpullback_mulInvariantVectorField") for a Lie group of the class specified above, without requiring $E$ to be complete.
