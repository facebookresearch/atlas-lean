# Smooth partition of unity on a set

Let $\iota$ be an index type, $E$ a real normed space, $I$ a model with corners on $E$ with model space $H$, and $M$ a topological space with an atlas of charts to $H$. No finite-dimensionality, Hausdorff, compactness or smoothness assumption on $M$ is made. Let $s\subseteq M$ (by default $s=M$).

A smooth partition of unity on $s$ indexed by $\iota$ is a family $(\rho_i)_{i\in\iota}$ of maps $\rho_i:M\to\mathbb{R}$ such that:

1. each $\rho_i$ is $C^\infty$, with respect to $I$ on $M$ and the trivial model on $\mathbb{R}$;
2. the supports $\{x:\rho_i(x)\ne0\}$, $i\in\iota$, form a locally finite family;
3. $\rho_i(x)\ge0$ for every $i$ and every $x\in M$;
4. $\sum_i\rho_i(x)=1$ for every $x\in s$;
5. $\sum_i\rho_i(x)\le1$ for every $x\in M$.

Here $\sum_i\rho_i(x)$ is the sum of the nonzero terms $\rho_i(x)$ when there are finitely many of them, and $0$ otherwise.

## Sources

- Mathlib, [`SmoothPartitionOfUnity`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/PartitionOfUnity.lean#L123 "SmoothPartitionOfUnity").
