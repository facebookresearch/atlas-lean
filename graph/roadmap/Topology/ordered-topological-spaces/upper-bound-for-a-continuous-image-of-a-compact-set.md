# Upper bound for a continuous image of a compact set

Let $X$ be a topological space and let $Y$ be a nonempty linearly ordered set with a topology in which every upper ray $[y,\infty)$ is closed. If $K\subseteq X$ is compact and $f:X\to Y$ is continuous on $K$, then $f(K)$ has an upper bound in $Y$:

$$
\exists M\in Y\quad\forall x\in K,\qquad f(x)\le M.
$$

The set $K$ may be empty.

## Sources

- Mathlib, [`IsCompact.bddAbove_image`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/Compact.lean#L359 "IsCompact.bddAbove_image").
