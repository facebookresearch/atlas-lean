# The pole has the same coefficient for every shift

For every shift $a\in\mathbb R/\mathbb Z$, choose its representative $\alpha\in(0,1]$. Write $\zeta(a,s)$ for the Hurwitz zeta function obtained by continuing $\sum_{n=0}^{\infty}(n+\alpha)^{-s}$ from $\operatorname{Re}s>1$. Then $\lim_{s\to1,\,s\ne1}(s-1)\zeta(a,s)=1$ as a complex limit.

Source: Mathlib, [HurwitzZeta, line 83](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/HurwitzZeta.lean#L83 "HurwitzZeta.hurwitzZeta_residue_one").
