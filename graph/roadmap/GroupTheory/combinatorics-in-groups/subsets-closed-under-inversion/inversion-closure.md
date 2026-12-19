# A membership test for inversion symmetry

Let $X$ have an operation $x\mapsto x^{-1}$ with $(x^{-1})^{-1}=x$ for every $x$. For $S\subseteq X$, write $S^{-1}=\{x\in X:x^{-1}\in S\}$. Then $S^{-1}=S$ if and only if $x^{-1}\in S$ for every $x\in S$. The condition also applies to the empty set.

Source: Mathlib, [Set.isSelfInv_iff_forall_inv_mem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Pointwise/Set/SelfInv.lean#L111 "Set.isSelfInv_iff_forall_inv_mem").
