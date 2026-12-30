# Boundary of a group two-chain

Let $k$ be a commutative ring, $G$ a group and $A$ a $k$-module with a left action $\rho$ of $G$ by $k$-linear automorphisms. For $t$ in an index set $S$ and $a\in A$, let $\delta_t(a)$ be the function on $S$ with value $a$ at $t$ and zero elsewhere.

The boundary from finitely supported functions on $G\times G$ to finitely supported functions on $G$, both with values in $A$, is the $k$-linear map

$$
\partial_2:\bigoplus_{G\times G} A\longrightarrow\bigoplus_G A,\qquad
\delta_{(g,h)}(a)\longmapsto \delta_h\bigl(\rho(g^{-1})a\bigr)-\delta_{gh}(a)+\delta_g(a).
$$

Here $g,h\in G$ may be equal or the identity. Contributions at the same index add in $A$.

## Sources

- Mathlib, [`groupHomology.d₂₁`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Homological/GroupHomology/LowDegree.lean#L141-L149), with the [coefficient assumptions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Homological/GroupHomology/LowDegree.lean#L53-L55) and [identification with the chain differential](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Homological/GroupHomology/LowDegree.lean#L252-L257).
