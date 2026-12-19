# Right inversions of a Coxeter group element

Let $(W,(s_i)_{i\in I})$ be a Coxeter system: the generators are indexed by a Coxeter matrix, with the corresponding Coxeter presentation. Write $\ell(w)$ for the least number of these generators whose ordered product is $w$. An element $t\in W$ is a right inversion of $w\in W$ if $t$ is a conjugate of some $s_i$ and $\ell(wt)<\ell(w)$.

## Idea

Inverting a word reverses its order. A reflection is its own inverse, so a shortening step at the right of an inverse corresponds to one at the left of the original element.

Source: Mathlib, [CoxeterSystem.isRightInversion_inv_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Coxeter/Inversion.lean#L133 "CoxeterSystem.isRightInversion_inv_iff").

## Statements

- [Reflections shortening an element on the right](shortening-on-the-right.md) — `CoxeterSystem.IsRightInversion`.
- [Right inversions of an inverse and left inversions](inverting-the-element.md) — translates the right-hand test into the left-hand test by inverting the element.
