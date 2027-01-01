# One-boundaries in group homology

Let $k$ be a commutative ring, $G$ a group and $A$ a $k$-module with a left action $\rho$ of $G$ by $k$-linear automorphisms. Write $C_1(G;A)$ and $C_2(G;A)$ for the finitely supported $A$-valued functions on $G$ and $G\times G$, respectively.

The $k$-submodule of one-boundaries is the image of the [boundary of a group two-chain](boundary-of-a-group-two-chain.md):

$$
B_1(G;A)=\{b\in C_1(G;A):\text{ there exists }c\in C_2(G;A)\text{ with }\partial_2 c=b\}.
$$

In $\partial_2 c$, a coefficient $a=c(g,h)$ contributes $\rho(g^{-1})a$ at $h$, $-a$ at $gh$ and $a$ at $g$.

## Sources

- Mathlib, [`groupHomology.boundaries₁`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Homological/GroupHomology/LowDegree.lean#L394-L397), with the [coefficient assumptions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Homological/GroupHomology/LowDegree.lean#L53-L55) and [boundary map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Homological/GroupHomology/LowDegree.lean#L141-L149).
