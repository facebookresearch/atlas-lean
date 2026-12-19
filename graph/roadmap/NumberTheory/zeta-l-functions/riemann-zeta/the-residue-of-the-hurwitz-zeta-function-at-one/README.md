# The residue of the Hurwitz zeta function at one

For every shift $a\in\mathbb R/\mathbb Z$, choose its representative $\alpha\in(0,1]$. Write $\zeta(a,s)$ for the Hurwitz zeta function obtained by continuing $\sum_{n=0}^{\infty}(n+\alpha)^{-s}$ from $\operatorname{Re}s>1$. Then $\lim_{s\to1,\,s\ne1}(s-1)\zeta(a,s)=1$ as a complex limit.

## Idea

Changing the shift changes the individual summands but not their leading large-index behaviour. In the even–odd decomposition, the odd part is entire, so it has no polar contribution.

## Statements

- [The pole has the same coefficient for every shift](the-pole-has-the-same-coefficient-for-every-shif.md) — `HurwitzZeta.hurwitzZeta_residue_one`.

## In Mathlib

- [`HurwitzZeta.hurwitzZetaEven_residue_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/HurwitzZetaEven.lean#L623 "HurwitzZeta.hurwitzZetaEven_residue_one") — The even part supplies the residue.
- [`HurwitzZeta.differentiable_hurwitzZetaOdd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/HurwitzZetaOdd.lean#L466 "HurwitzZeta.differentiable_hurwitzZetaOdd") — The odd part is entire.
