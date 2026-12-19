# Testing containment of a subgroup image

For a homomorphism $f:G\to K$, a subgroup $A$ of $G$ and a subgroup $B$ of $K$, one has $f(A)\subseteq B$ if and only if $A\subseteq f^{-1}(B)$.

Source: Mathlib, [Map, line 196](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Subgroup/Map.lean#L196 "Subgroup.map_le_iff_le_comap").
