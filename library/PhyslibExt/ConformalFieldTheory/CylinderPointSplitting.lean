/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
The formal Schwarzian definition and the unit-scale exponential calculation are adapted from
VOA/Modularity/Schwarzian.lean in Fedor-Popov/Lean_VOA,
commit b38cd3d8adb991088a070cd1621d0fb2a6f0eee3.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache License, Version 2.0.
Original author: Fedor K. Popov.
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Point splitting for the free-boson current on a cylinder

## i. Overview

For a complex scale `a`, let `X` be the formal variable, `Eₐ = exp(aX)` and
`Uₐ = Σₙ aⁿXⁿ/(n+1)!`. The formal normalized kernel is `Kₐ = Eₐ Uₐ⁻²`.
Since `Uₐ` has constant coefficient `1`, this inverse is defined by a unit for every `a`.
For `a ≠ 0`, it describes the double-pole normalization of the analytic current kernel
`a² exp(a x)/(exp(a x)-1)²` near zero; at `a = 0`, its regular extension is `K₀ = 1`.
The first three coefficients are `1`, `0` and `-a²/12`.

The coefficient shift `Rₐ = Σₙ coeff(n+2,Kₐ)Xⁿ` satisfies `Kₐ = 1 + X²Rₐ`.
Half its constant coefficient is `-a²/24`. This computes the scalar vacuum correction in
the point-splitting convention `T = (1/2):JJ:`, rather than the full stress operator.

The plane-current normalization is `JJ ~ 1/x²`, obtained from the scalar convention in
Tong's (4.23) by `J = i sqrt(2/α') ∂X`. His (4.25) then reads `T = (1/2) :JJ:`.
The formal regular-part operation below implements subtraction of that plane double pole.

For the coordinate change `z = exp(a w)` with `a ≠ 0`, the scalar term accompanies the
transformed plane stress operator. Tong's `z = exp(-i w)` gives `+1/24` when `c = 1`.
He derives that special case from the Schwarzian law; the general-scale formal
point-splitting calculation is derived here. The formal Schwarzian uses the power-series
inverse, which is zero when the derivative has zero constant coefficient.

## ii. Key results

- `cylinderCurrent_coeff_two`: the finite part of the cylinder-current two-point kernel.
- `half_constantCoeff_currentRegularPart`: the scalar point-splitting correction.
- `schwarzian_expMinusOne`: the corresponding unit-scale formal Schwarzian.
- `half_constantCoeff_currentRegularPart_eq_schwarzian`: the scalar correction equals the `c = 1`
  Schwarzian correction at unit scale.

## iii. Table of contents

- A. The normalized cylinder-current kernel.
- B. Its short-distance coefficients and scalar finite part.
- C. The formal Schwarzian calculation.

## iv. References

- [P. Di Francesco, P. Mathieu and D. Sénéchal, *Conformal Field Theory*][difrancesco1997cft].
- [Fedor K. Popov, *LeanVOA: Formal Schwarzian of the exponential coordinate*][popov2026schwarzian].
  Credit to the LeanVOA project of Fedor K. Popov and Leonardo Rastelli for the adapted calculation.
- [David Tong, *String Theory* (§4.4, (4.31)–(4.32), p. 84;
  §4.4.1, (4.33), p. 85)][tong2009stringcft].
- [David Tong, *String Theory*
  (§4.3.1, (4.23), p. 78; §4.3.3, (4.25), p. 80)][tong2009stringcft].
-/

@[expose] public section

namespace ConformalFieldTheory

open PowerSeries

/-! ## A. The normalized cylinder-current kernel -/

/-- The complex formal series `reducedExp = Σₙ Xⁿ/(n+1)!`, with constant coefficient `1`.
It is defined by these coefficients and satisfies `exp(X)-1 = X * reducedExp`. -/
noncomputable def reducedExp : PowerSeries ℂ :=
  mk fun n => algebraMap ℚ ℂ (1 / (n + 1).factorial)

/-- For `a : ℂ`, `scaledExp a = rescale a (exp ℂ) = Σₙ aⁿXⁿ/n!` is the formal
exponential series in the variable `X` at scale `a`. -/
noncomputable def scaledExp (a : ℂ) : PowerSeries ℂ := rescale a (exp ℂ)

/-- For `a : ℂ`, `cylinderCurrent a = exp(aX) * Uₐ⁻²`, where
`Uₐ = Σₙ aⁿXⁿ/(n+1)!` and `X` is the formal variable. The inverse is the power-series
inverse; `Uₐ` has constant coefficient `1`, so it is a unit for every `a`.
For nonzero `a`, this is the formal double-pole normalization of the analytic current
kernel `a² exp(a x)/(exp(a x)-1)²` near zero. At `a = 0` it is the regular extension `1`. -/
noncomputable def cylinderCurrent (a : ℂ) : PowerSeries ℂ :=
  scaledExp a * (rescale a reducedExp)⁻¹ ^ 2

/-- The formal series `Σₙ Xⁿ/(n+1)!` has constant coefficient `1`. -/
lemma reducedExp_constantCoeff : constantCoeff reducedExp = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  norm_num [reducedExp, coeff_mk, Nat.factorial]

/-- The coefficient of `X` in the formal series `Σₙ Xⁿ/(n+1)!` is `1/2`. -/
lemma reducedExp_coeff_one : coeff 1 reducedExp = (1 / 2 : ℂ) := by
  norm_num [reducedExp, coeff_mk, Nat.factorial]

/-- The coefficient of `X²` in the formal series `Σₙ Xⁿ/(n+1)!` is `1/6`. -/
lemma reducedExp_coeff_two : coeff 2 reducedExp = (1 / 6 : ℂ) := by
  norm_num [reducedExp, coeff_mk, Nat.factorial]

/-- In complex formal power series, `exp(X)-1 = X * reducedExp`, where
`reducedExp = Σₙ Xⁿ/(n+1)!`. -/
lemma exp_sub_one_eq_X_mul_reducedExp :
    exp ℂ - 1 = X * reducedExp := by
  simpa [reducedExp, coeff_exp] using sub_const_eq_X_mul_shift (exp ℂ)

/-- For every `a : ℂ`, `exp(aX)-1 = aX * Uₐ` as formal power series, where
`Uₐ = Σₙ aⁿXⁿ/(n+1)! = rescale a reducedExp` and `exp(aX) = scaledExp a`. -/
lemma scaledExp_sub_one (a : ℂ) :
    scaledExp a - 1 = C a * X * rescale a reducedExp := by
  have h := congrArg (rescale a) exp_sub_one_eq_X_mul_reducedExp
  simpa [scaledExp, map_sub, map_one, map_mul, rescale_X] using h

private lemma rescale_reducedExp_constantCoeff (a : ℂ) :
    constantCoeff (rescale a reducedExp) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
  simpa using reducedExp_constantCoeff

private lemma scaledExp_constantCoeff (a : ℂ) : constantCoeff (scaledExp a) = 1 := by
  unfold scaledExp
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
  simp

private lemma scaledExp_coeff_one (a : ℂ) : coeff 1 (scaledExp a) = a := by
  norm_num [scaledExp, coeff_rescale, coeff_exp, Nat.factorial]

private lemma rescale_reducedExp_inv_coeff_zero (a : ℂ) :
    coeff 0 (rescale a reducedExp)⁻¹ = 1 := by
  simp [coeff_inv, rescale_reducedExp_constantCoeff]

private lemma rescale_reducedExp_inv_coeff_one (a : ℂ) :
    coeff 1 (rescale a reducedExp)⁻¹ = -a / 2 := by
  have hdiag : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
  rw [coeff_inv, hdiag]
  simp [rescale_reducedExp_constantCoeff, coeff_rescale, reducedExp_coeff_one,
    rescale_reducedExp_inv_coeff_zero]
  ring

private lemma rescale_reducedExp_inv_coeff_two (a : ℂ) :
    coeff 2 (rescale a reducedExp)⁻¹ = a ^ 2 / 12 := by
  have hdiag : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := rfl
  rw [coeff_inv, hdiag]
  simp [rescale_reducedExp_constantCoeff, coeff_rescale, reducedExp_coeff_one,
    reducedExp_coeff_two, rescale_reducedExp_inv_coeff_zero,
    rescale_reducedExp_inv_coeff_one]
  ring

/-- For every `a : ℂ`, `cylinderCurrent a * Uₐ² = exp(aX)`, where
`Uₐ = Σₙ aⁿXⁿ/(n+1)!`, `exp(aX) = scaledExp a`, and
`cylinderCurrent a = exp(aX)Uₐ⁻²`. The denominator has constant coefficient `1`. -/
lemma cylinderCurrent_mul_denominator (a : ℂ) :
    cylinderCurrent a * (rescale a reducedExp) ^ 2 = scaledExp a := by
  have hu : (rescale a reducedExp)⁻¹ * rescale a reducedExp = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp [rescale_reducedExp_constantCoeff])
  calc
    cylinderCurrent a * (rescale a reducedExp) ^ 2 =
        scaledExp a * ((rescale a reducedExp)⁻¹ * rescale a reducedExp) ^ 2 := by
      unfold cylinderCurrent
      ring
    _ = scaledExp a := by rw [hu, one_pow, mul_one]

/-- For every `a : ℂ`, multiplying `cylinderCurrent a` by `(exp(aX)-1)²` gives
`a²X² exp(aX)`. For nonzero `a`, this clears the denominator in the analytic
current-kernel formula `a²X² exp(aX)/(exp(aX)-1)²`; the displayed formal identity also holds
at `a = 0`. -/
lemma cylinderCurrent_mul_scaledExp_sub_one_sq (a : ℂ) :
    cylinderCurrent a * (scaledExp a - 1) ^ 2 = C a ^ 2 * X ^ 2 * scaledExp a := by
  rw [scaledExp_sub_one, ← cylinderCurrent_mul_denominator a]
  ring

/-- The zero-scale cylinder-current kernel is the constant series `1`. -/
lemma cylinderCurrent_zero : cylinderCurrent 0 = 1 := by
  simp [cylinderCurrent, scaledExp, reducedExp_constantCoeff]

/-! ## B. Short-distance coefficients -/

/-- For every complex scale `a`, the formal kernel `exp(aX)Uₐ⁻²`, where
`Uₐ = Σₙ aⁿXⁿ/(n+1)!`, has constant coefficient `1`. -/
lemma cylinderCurrent_constantCoeff (a : ℂ) : constantCoeff (cylinderCurrent a) = 1 := by
  simp [cylinderCurrent, scaledExp_constantCoeff, rescale_reducedExp_constantCoeff]

/-- For every complex scale `a`, the coefficient of `X` in the formal kernel
`exp(aX)Uₐ⁻²`, where `Uₐ = Σₙ aⁿXⁿ/(n+1)!`, is zero. -/
lemma cylinderCurrent_coeff_one (a : ℂ) : coeff 1 (cylinderCurrent a) = 0 := by
  rw [cylinderCurrent, coeff_one_mul, coeff_one_pow]
  norm_num [scaledExp_coeff_one, rescale_reducedExp_constantCoeff,
    rescale_reducedExp_inv_coeff_one, scaledExp_constantCoeff]
  ring

/-- For every complex scale `a`, the coefficient of `X²` in `cylinderCurrent a` is
`-a²/12`, where `cylinderCurrent a = exp(aX)Uₐ⁻²` and `Uₐ = Σₙ aⁿXⁿ/(n+1)!`.

Source: The formal short-distance coefficient calculation is derived here. -/
theorem cylinderCurrent_coeff_two (a : ℂ) : coeff 2 (cylinderCurrent a) = -a ^ 2 / 12 := by
  have hdiag : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := rfl
  have hdiagOne : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
  norm_num [cylinderCurrent, scaledExp, pow_two, coeff_mul, hdiag, hdiagOne,
    coeff_rescale, coeff_exp,
    rescale_reducedExp_inv_coeff_zero, rescale_reducedExp_inv_coeff_one,
    rescale_reducedExp_inv_coeff_two]
  ring

/-- For `a : ℂ`, `currentRegularPart a = Σₙ cₙ₊₂Xⁿ`, where `cₙ` are the coefficients of
`cylinderCurrent a = exp(aX)Uₐ⁻²` and `Uₐ = Σₙ aⁿXⁿ/(n+1)!`.
This definition shifts the coefficients by two and satisfies the reconstruction identity
`cylinderCurrent a = 1 + X² * currentRegularPart a`. -/
noncomputable def currentRegularPart (a : ℂ) : PowerSeries ℂ :=
  mk fun n => coeff (n + 2) (cylinderCurrent a)

/-- For every `a : ℂ`, `cylinderCurrent a = 1 + X² * currentRegularPart a`.
Here the kernel is `exp(aX)Uₐ⁻²` with `Uₐ = Σₙ aⁿXⁿ/(n+1)!`, and the regular part
is the series whose coefficient at `n` is the kernel's coefficient at `n+2`. -/
lemma cylinderCurrent_eq (a : ℂ) :
    cylinderCurrent a = 1 + X ^ 2 * currentRegularPart a := by
  ext n
  cases n with
  | zero =>
    simpa [coeff_X_pow_mul'] using cylinderCurrent_constantCoeff a
  | succ n =>
    cases n with
    | zero => simp [coeff_X_pow_mul', cylinderCurrent_coeff_one]
    | succ n => simp [coeff_X_pow_mul', currentRegularPart, coeff_mk]

/-- For every `a : ℂ`, the constant coefficient of `currentRegularPart a` is `-a²/12`.
The regular part shifts by two the coefficients of the formal kernel `exp(aX)Uₐ⁻²`,
where `Uₐ = Σₙ aⁿXⁿ/(n+1)!`. -/
lemma currentRegularPart_constantCoeff (a : ℂ) :
    constantCoeff (currentRegularPart a) = -a ^ 2 / 12 := by
  rw [← coeff_zero_eq_constantCoeff_apply, currentRegularPart, coeff_mk]
  exact cylinderCurrent_coeff_two a

/-- For every `a : ℂ`, `(1/2) * constantCoeff (currentRegularPart a) = -a²/24`.
Here `currentRegularPart a = Σₙ cₙ₊₂Xⁿ`, where `cₙ` are the coefficients of
`cylinderCurrent a = exp(aX)Uₐ⁻²` and `Uₐ = Σₙ aⁿXⁿ/(n+1)!`; `X` is the formal variable.
With the normalized plane current `JJ ~ 1/(z₁-z₂)²` and `T = (1/2):JJ:`, this is the
scalar plane-vacuum correction from point splitting in `w` for `z = exp(a w)` when `a ≠ 0`.
At `a = 0` the coefficient formula is its formal extension. At `a = -i` it gives `1/24`.

Source: [David Tong, *String Theory*
(§4.4.1, (4.33), p. 85)][tong2009stringcft], for the scalar `c/24` term at
`z = exp(-i w)`, derived there from the Schwarzian law, with `c = 1` here.
The general scale and formal point-splitting coefficient computation are derived here. -/
theorem half_constantCoeff_currentRegularPart (a : ℂ) :
    (1 / 2 : ℂ) * constantCoeff (currentRegularPart a) =
    -a ^ 2 / 24 := by
  rw [currentRegularPart_constantCoeff]
  ring

/-! ## C. The formal Schwarzian calculation -/

/-- For `f : PowerSeries ℂ`, the formal Schwarzian is
`schwarzian f = f‴(f′)⁻¹ - (3/2)(f″(f′)⁻¹)²`, where primes are formal derivatives
and inverse means power-series inverse. A series with zero constant coefficient has inverse
zero, so this expression is zero if `f′` has zero constant coefficient.
When that coefficient is nonzero, `f′` is a unit and the expression represents the
Schwarzian of the coordinate change `f`.

Source: [David Tong, *String Theory* (§4.4, (4.32), p. 84)][tong2009stringcft].
The formal definition is adapted from [Fedor K. Popov, *LeanVOA: Formal Schwarzian of the
exponential coordinate*][popov2026schwarzian], declaration `VOA.schwarzian`. -/
noncomputable def schwarzian (f : PowerSeries ℂ) : PowerSeries ℂ :=
  derivative (derivative (derivative f)) * (derivative f)⁻¹ -
    (3 / 2 : ℂ) • (derivative (derivative f) * (derivative f)⁻¹) ^ 2

/-- The complex formal series `expMinusOne = exp(X)-1`, with zero constant coefficient
and linear coefficient `1`. It is the unit-scale exponential coordinate in the variable `X`. -/
noncomputable def expMinusOne : PowerSeries ℂ := exp ℂ - 1

/-- The constant coefficient of the complex formal series `expMinusOne = exp(X)-1` is zero. -/
lemma constantCoeff_expMinusOne : constantCoeff expMinusOne = 0 := by
  simp [expMinusOne]

/-- The coefficient of `X` in the complex formal series `expMinusOne = exp(X)-1` is `1`. -/
lemma coeff_one_expMinusOne : coeff 1 expMinusOne = 1 := by
  simp [expMinusOne, coeff_exp]

/-- The formal derivative of the complex series `expMinusOne = exp(X)-1` is `exp(X)`. -/
lemma derivative_expMinusOne : derivative expMinusOne = exp ℂ := by
  simp [expMinusOne, derivative_exp]

/-- For the complex formal series `expMinusOne = exp(X)-1`,
`schwarzian expMinusOne` is the constant series `-1/2`.
The operation is `f‴(f′)⁻¹ - (3/2)(f″(f′)⁻¹)²` with formal derivatives and power-series
inverse. Here `f′ = exp(X)` has constant coefficient `1`, so the inverse is a unit inverse.

Source: [Fedor K. Popov, *LeanVOA: Formal Schwarzian of the
exponential coordinate*][popov2026schwarzian], declaration `VOA.schwarzian_expMinusOne`.
The definition and computation are adapted from Fedor K. Popov's code; credit also to the
LeanVOA project of Popov and Leonardo Rastelli. -/
theorem schwarzian_expMinusOne : schwarzian expMinusOne =
    (-(1 / 2) : ℂ) • (1 : PowerSeries ℂ) := by
  have hd1 := derivative_expMinusOne
  have hd2 : derivative (derivative expMinusOne) = exp ℂ := by
    rw [hd1, derivative_exp]
  have hd3 : derivative (derivative (derivative expMinusOne)) = exp ℂ := by
    rw [hd2, derivative_exp]
  have hinv : exp ℂ * (exp ℂ)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  rw [schwarzian, hd3, hd2, hd1, hinv, one_pow]
  calc
    (1 : PowerSeries ℂ) - (3 / 2 : ℂ) • 1 = ((1 : ℂ) - 3 / 2) • 1 := by
      rw [sub_smul, one_smul]
    _ = (-(1 / 2) : ℂ) • 1 := by norm_num

/-- Half the constant coefficient of `currentRegularPart 1` equals `1/12` times the
constant coefficient of `schwarzian expMinusOne`.
Here the regular part shifts by two the coefficients of `exp(X)U⁻²`,
`U = Σₙ Xⁿ/(n+1)!`, and `expMinusOne = exp(X)-1`.
The Schwarzian is `f‴(f′)⁻¹ - (3/2)(f″(f′)⁻¹)²` with formal derivatives and power-series
inverse. This is the plane coordinate as a function of the cylinder coordinate, the orientation
`S(z,w)` in Tong's cylinder example. Both sides are `-1/24`; the coefficient is `c/12` for `c = 1`.

Source: [David Tong, *String Theory*
(§4.4, (4.31)–(4.32), p. 84; §4.4.1, (4.33), p. 85)][tong2009stringcft].
The unit-scale identification of the formal point-splitting constant with the Schwarzian
is derived here, using the adapted exponential Schwarzian calculation in
[Fedor K. Popov, *LeanVOA: Formal Schwarzian of the
exponential coordinate*][popov2026schwarzian], declaration `VOA.schwarzian_expMinusOne`. -/
theorem half_constantCoeff_currentRegularPart_eq_schwarzian :
    (1 / 2 : ℂ) * constantCoeff (currentRegularPart 1) =
      (1 / 12 : ℂ) * constantCoeff (schwarzian expMinusOne) := by
  rw [half_constantCoeff_currentRegularPart, schwarzian_expMinusOne]
  norm_num

end ConformalFieldTheory
