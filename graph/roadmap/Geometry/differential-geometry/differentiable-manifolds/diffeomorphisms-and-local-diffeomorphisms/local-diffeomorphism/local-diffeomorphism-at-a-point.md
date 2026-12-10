# Local diffeomorphism at a point

Let $\mathbb{k}$ be a nontrivially normed field, $E$ and $F$ normed vector spaces over $\mathbb{k}$, $H$ and $G$ topological spaces, $I$ a model with corners on $E$ with model space $H$ and $J$ a model with corners on $F$ with model space $G$. Let $M$ be a topological space charted on $H$ and $N$ a topological space charted on $G$, and let $n\in\mathbb{N}\cup\{\infty,\omega\}$. Let $f:M\to N$ be a map and $x\in M$.

$f$ is a $C^n$ local diffeomorphism at $x$ with respect to $I$ and $J$ when there are an open set $U\subseteq M$ containing $x$, an open set $V\subseteq N$ and a bijection $\Phi:U\to V$ such that $\Phi$ is $C^n$ on $U$ and $\Phi^{-1}$ is $C^n$ on $V$ (in the manifold sense, with respect to $I$ and $J$), and $f$ agrees with $\Phi$ on $U$.

## Sources

- Mathlib, [`IsLocalDiffeomorphAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/LocalDiffeomorph.lean#L159 "IsLocalDiffeomorphAt").
