# The bracket of left-invariant fields is determined at the identity

Let $\mathbb{k}$ be a nontrivially normed field and $E$ a complete normed vector space over $\mathbb{k}$. Let $G$ be a group with a manifold structure modelled on $I:H\to E$, a model with corners for the chart space $H$. Assume that the manifold, the multiplication and the inversion are of class $C^3$ if $\mathbb{k}$ is isometrically isomorphic as a field to $\mathbb{R}$ or $\mathbb{C}$, and analytic otherwise.

Write $1$ for the identity of $G$ and $L_g(h)=gh$ for left translation by $g$. Each $u\in T_1G$ defines a vector field $X_u$ by $X_u(g)=D(L_g)_1(u)$. For any $v,w\in T_1G$, let $B=[X_v,X_w]$ be the Lie bracket of their vector fields. Then $X_{B(1)}=B$: at every $g\in G$,

$$
D(L_g)_1\bigl(B(1)\bigr)=B(g).
$$

Source: Mathlib, [`mulInvariantVector_mlieBracket`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/GroupLieAlgebra.lean#L214 "mulInvariantVector_mlieBracket").
