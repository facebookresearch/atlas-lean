# Differential of a diffeomorphism is an isomorphism

Let $\mathbb{k}$ be a nontrivially normed field, $E$ and $F$ normed vector spaces over $\mathbb{k}$, $H$ and $G$ topological spaces, $I$ a model with corners on $E$ with model space $H$ and $J$ a model with corners on $F$ with model space $G$. Let $M$ be a topological space charted on $H$ and $N$ a topological space charted on $G$, and let $n\in\mathbb{N}\cup\{\infty,\omega\}$. Let $\Phi$ be a $C^n$ diffeomorphism from $M$ to $N$ with respect to $I$ and $J$, assume $n\ne 0$, and let $x\in M$.

This defines a continuous $\mathbb{k}$-linear equivalence from the tangent space $T_xM$ (relative to $I$) to the tangent space $T_{\Phi(x)}N$ (relative to $J$), that is, a linear bijection continuous in both directions, whose forward map is the differential $d\Phi_x$ of $\Phi$ at $x$.

## Sources

- Mathlib, [`Diffeomorph.mfderivToContinuousLinearEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/LocalDiffeomorph.lean#L446 "Diffeomorph.mfderivToContinuousLinearEquiv").
