# Right inversions of an inverse and left inversions

Let $(W,(s_i)_{i\in I})$ be a Coxeter system: the generators are indexed by a Coxeter matrix, with the corresponding Coxeter presentation. Write $\ell(w)$ for the least number of these generators whose ordered product is $w$. For $w,t\in W$, the element $t$ is a right inversion of $w^{-1}$ if and only if it is a left inversion of $w$. The former requires $t$ to be conjugate to a simple generator and $\ell(w^{-1}t)<\ell(w^{-1})$; the latter requires that same reflection condition and $\ell(tw)<\ell(w)$.

Source: Mathlib, [CoxeterSystem.isRightInversion_inv_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Coxeter/Inversion.lean#L133 "CoxeterSystem.isRightInversion_inv_iff").
