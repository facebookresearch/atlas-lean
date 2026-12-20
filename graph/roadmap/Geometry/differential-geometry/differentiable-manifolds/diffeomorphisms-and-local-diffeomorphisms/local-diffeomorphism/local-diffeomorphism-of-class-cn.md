# Local diffeomorphism of class C^n

Let $\mathbb{k}$ be a nontrivially normed field, $E$ and $F$ normed vector spaces over $\mathbb{k}$, $H$ and $G$ topological spaces, $I$ a model with corners on $E$ with model space $H$ and $J$ a model with corners on $F$ with model space $G$. Let $M$ be a topological space charted on $H$ and $N$ a topological space charted on $G$, and let $n\in\mathbb{N}\cup\{\infty,\omega\}$. Let $f:M\to N$ be a map.

$f$ is a $C^n$ local diffeomorphism with respect to $I$ and $J$ when it is a $C^n$ local diffeomorphism at every point $x\in M$: there are an open set $U\subseteq M$ containing $x$, an open set $V\subseteq N$ and a bijection $\Phi:U\to V$ such that $\Phi$ is $C^n$ on $U$, $\Phi^{-1}$ is $C^n$ on $V$, and $f=\Phi$ on $U$; here $C^n$ is in the manifold sense, with respect to $I$ and $J$.

## Sources

- Mathlib, [`IsLocalDiffeomorph`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/LocalDiffeomorph.lean#L274 "IsLocalDiffeomorph").
