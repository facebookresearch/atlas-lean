# Lie algebra structure on the tangent space at the identity

Let $\mathbb{k}$ be a nontrivially normed field, $E$ a complete normed space over $\mathbb{k}$, $I$ a model with corners on $E$ with model space $H$, and $G$ a Lie group modelled on $I$, of class $C^3$ if $\mathbb{k}$ is isomorphic to $\mathbb{R}$ or to $\mathbb{C}$ by a field isomorphism that preserves the norm, and analytic ($C^\omega$) otherwise. For $v\in T_1G$ let $X_v$ be the left-invariant vector field $X_v(g)=D(L_g)_1(v)$, where $L_g(h)=gh$.

Then the tangent space $T_1G$, with its $\mathbb{k}$-vector space structure and the bracket $[v,w]=[X_v,X_w](1)$, the Lie bracket of the vector fields $X_v$ and $X_w$ evaluated at the identity, is a Lie algebra over $\mathbb{k}$: the bracket is additive in each argument, satisfies $[v,v]=0$, the Jacobi identity in the form $[u,[v,w]]=[[u,v],w]+[v,[u,w]]$, and $[v,c\,w]=c\,[v,w]$ for $c\in\mathbb{k}$.

## Sources

- Mathlib, [`instLieAlgebraGroupLieAlgebra`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/GroupLieAlgebra.lean#L262 "instLieAlgebraGroupLieAlgebra").
