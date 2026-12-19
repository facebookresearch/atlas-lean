# A tensorial operation depends only on the value at the point

Let $k$ be a complete nontrivially normed field, $I$ a model with corners on a normed $k$-space $E$, and $M$ a charted space with model $I$. Let $V\to M$ be a topological vector bundle whose model fibre $F$ is a finite-dimensional normed $k$-space, and suppose $V$ is a $C^1$ vector bundle with respect to $I$. Let $A$ be a $k$-vector space, $x\in M$, and $\Phi$ a map from all sections of $V$ to $A$ that is tensorial at $x$, meaning:

- $\Phi(f\sigma)=f(x)\,\Phi(\sigma)$ whenever the function $f:M\to k$ and the section $\sigma$ are differentiable at $x$;
- $\Phi(\sigma+\sigma')=\Phi(\sigma)+\Phi(\sigma')$ whenever $\sigma$ and $\sigma'$ are differentiable at $x$.

Here a section $\sigma$ is differentiable at $x$ when $y\mapsto(y,\sigma(y))$ into the total space is differentiable at $x$. If $\sigma$ and $\sigma'$ are sections differentiable at $x$ with $\sigma(x)=\sigma'(x)$, then $\Phi(\sigma)=\Phi(\sigma')$.

## Sources

- Mathlib, [`TensorialAt.pointwise`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/Tensoriality.lean#L133 "TensorialAt.pointwise").
