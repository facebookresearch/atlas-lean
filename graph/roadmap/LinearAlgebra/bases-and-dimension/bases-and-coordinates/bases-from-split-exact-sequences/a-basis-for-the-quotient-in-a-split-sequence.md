# A basis for the quotient in a split sequence

Consider an exact sequence of modules over a ring $R$, with maps $f:K\to M$ and $g:M\to P$, where $g$ is onto and $s:M\to K$ is an $R$-linear retraction of $f$, so $s\circ f$ is the identity on $K$. Let $(v_i)_{i\in I}$ be a basis of $M$. Suppose maps $a:A\to I$ and $b:B\to I$ have images covering $I$, $a$ is injective, every $s(v_{a(j)})$ vanishes, and the family $s(v_{b(j)})$ is linearly independent. Then the vectors $g(v_{a(j)})$, indexed by $A$, form a basis of $P$.

Source: Mathlib, [`Module.Basis.ofSplitExact`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Basis/Exact.lean#L94 "Module.Basis.ofSplitExact").
