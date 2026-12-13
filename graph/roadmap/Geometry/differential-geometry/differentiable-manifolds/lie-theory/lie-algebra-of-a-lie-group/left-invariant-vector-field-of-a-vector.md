# Vector field obtained by differentiating left translations

Let $\mathbb{k}$ be a nontrivially normed field, $I$ a model with corners on a normed space $E$ over $\mathbb{k}$ with model space $H$, and $G$ a group with a topology and an atlas of charts to $H$. No smoothness of $G$ or of its operations is assumed.

For $v\in T_1G$, the vector field $X_v$ obtained from $v$ by differentiating left translations is given at $g\in G$ by $X_v(g)=D(L_g)_1(v)\in T_gG$: the image of $v$ under the manifold derivative at $1$ of left multiplication $L_g:G\to G$, $h\mapsto gh$. When $L_g$ is not differentiable at $1$, this derivative is taken to be $0$.

## Sources

- Mathlib, [`mulInvariantVectorField`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/GroupLieAlgebra.lean#L62 "mulInvariantVectorField").
