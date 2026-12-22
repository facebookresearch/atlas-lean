# Level-one modular forms and their graded ring

Let $M_k$ denote the complex vector space of holomorphic modular forms of integral weight $k$ for $\mathrm{SL}_2(\mathbb Z)$, holomorphic also at the cusp. In the direct sum $M=\bigoplus_{k\in\mathbb Z}M_k$, evaluation at the normalized Eisenstein series $E_4\in M_4$ and $E_6\in M_6$ gives a complex algebra isomorphism $\mathbb C[X,Y]\to M$, sending $X$ to $E_4$ and $Y$ to $E_6$. Thus every element of the graded ring has a unique polynomial expression in these two forms.

## Idea

The variables have weights $4$ and $6$, not weight one. To read off the part of weight $k$, keep only the monomials $X^aY^b$ with $4a+6b=k$. For weight $12$ these are $X^3$ and $Y^2$: they give two linearly independent forms even though their normalized Fourier expansions both have constant term one. In weight zero the only monomial is the constant.

## Statements

- [Polynomial coordinates for the graded ring](polynomial-coordinates-for-the-graded-ring.md) — `ModularForm.mvPolynomialEquiv`.

## In Mathlib

- [`ModularFormClass.levelOne_weight_zero_const`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ModularForms/LevelOne/Basic.lean#L110 "ModularFormClass.levelOne_weight_zero_const") — the constant polynomials account for all weight-zero forms.
- [`ModularForm.dimension_level_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ModularForms/LevelOne/DimensionFormula.lean#L262 "ModularForm.dimension_level_one") — the dimension formula for each nonnegative even weight counts the corresponding monomials.
- [`ModularForm.mvPolynomialEquiv_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ModularForms/LevelOne/GradedRing.lean#L374 "ModularForm.mvPolynomialEquiv_apply") — evaluating the isomorphism on a polynomial is precisely substitution of the two Eisenstein series.
