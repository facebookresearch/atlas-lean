# Group law on cubical homotopy classes

Let $X$ be a topological space, $x_0\in X$ and $N$ a nonempty index set with decidable equality. Give $I^N$, where $I=[0,1]$, the product topology. Its boundary consists of the points with some coordinate equal to $0$ or $1$. Write $[p]$ for the class of a continuous map $p\colon I^N\to X$ sending the boundary to $x_0$, up to [homotopy relative to the boundary](homotopy-relative-subset.md).

Fix $i\in N$. For two such maps $p,q$, write $p\star_i q$ for their concatenation along coordinate $i$. At $s\in I^N$, evaluate $p$ with $s_i$ replaced by $2s_i$ if $s_i\le 1/2$, and $q$ with $s_i$ replaced by $2s_i-1$ if $s_i\ge 1/2$, leaving all other coordinates unchanged. Both halves give $x_0$ at the join. Write $r_i$ for the reflection replacing $s_i$ by $1-s_i$, and $c$ for the constant map at $x_0$.

These classes form a group with well-defined operations

$$[p]\cdot[q]=[q\star_i p],\qquad 1=[c],\qquad [p]^{-1}=[p\circ r_i].$$

In particular, for $N=\{1,\ldots,n\}$ with $n\ge 1$, the [first-coordinate sum on $\pi_n(X,x_0)$](homotopy-group.md) is written in traversal order: $[p]+[q]=[p\star_1 q]=[q]\cdot[p]$.

## Sources

- Mathlib, [`GenLoop.transAt` and `GenLoop.symmAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Homotopy/HomotopyGroup.lean#L400-L418).
- Mathlib, [`HomotopyGroup.group`, `one_def`, `mul_spec` and `inv_spec`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Homotopy/HomotopyGroup.lean#L548-L601).
