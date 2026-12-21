# Northcott finiteness in a fixed number field

Let $K$ be a number field, $B\in\mathbb R$, and $H(x)$ the multiplicative height of $x\in K$: multiply $\max(1,|x|_v)$ over the finite places with their normalised absolute values, and over the infinite places with multiplicity one for real places and two for complex places. Then $\{x\in K:H(x)\le B\}$ is finite.

## Idea

Over the rationals, height bounds both ends of a reduced fraction: its numerator and denominator. Finiteness here is for a fixed field, not a statement about all algebraic numbers at once.

## Statements

- [Finiteness below a height bound](finiteness-below-a-height-bound.md) — `NumberField.finite_setOfPred_mulHeight₁_le`.

## In Mathlib

- [`Height.instNorthcottRealLogHeight₁OfMulHeight₁`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Height/Northcott.lean#L35 "Height.instNorthcottRealLogHeight₁OfMulHeight₁") — transfer of Northcott finiteness to the logarithmic height.
- [`Rat.mulHeight₁_eq_max`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Height/NumberField.lean#L533 "Rat.mulHeight₁_eq_max") — the numerator–denominator formula over the rationals.
