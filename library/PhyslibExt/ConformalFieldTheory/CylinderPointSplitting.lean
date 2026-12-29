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

/-- In $\mathbb C[[X]]$, let $U=\sum_{n\ge0}X^n/(n+1)!$. This defines the series $U$.

Source: derived here. -/
noncomputable def reducedExp : PowerSeries ℂ :=
  mk fun n => algebraMap ℚ ℂ (1 / (n + 1).factorial)

/-- For $a\in\mathbb C$, this defines $e^{aX}=\sum_{n\ge0}a^nX^n/n!$ in $\mathbb C[[X]]$.

Source: derived here. -/
noncomputable def scaledExp (a : ℂ) : PowerSeries ℂ := rescale a (exp ℂ)

/-- For $a\in\mathbb C$, in $\mathbb C[[X]]$ put $U_a=\sum_{n\ge0}a^nX^n/(n+1)!$ and
$K_a=e^{aX}(U_a^{-1})^2$. The inverse is the formal-series unit inverse, since $U_a(0)=1$. This
defines the series $K_a$.

Source: derived here. -/
noncomputable def cylinderCurrent (a : ℂ) : PowerSeries ℂ :=
  scaledExp a * (rescale a reducedExp)⁻¹ ^ 2

/-- In $\mathbb C[[X]]$, let $U=\sum_{n\ge0}X^n/(n+1)!$. Then $U(0)=1$.

Source: derived here. -/
lemma reducedExp_constantCoeff : constantCoeff reducedExp = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  norm_num [reducedExp, coeff_mk, Nat.factorial]

/-- In $\mathbb C[[X]]$, let $U=\sum_{n\ge0}X^n/(n+1)!$. Then $[X]U=1/2$, where $[X]$ denotes the
coefficient of $X$.

Source: derived here. -/
lemma reducedExp_coeff_one : coeff 1 reducedExp = (1 / 2 : ℂ) := by
  norm_num [reducedExp, coeff_mk, Nat.factorial]

/-- In $\mathbb C[[X]]$, let $U=\sum_{n\ge0}X^n/(n+1)!$. Then $[X^2]U=1/6$, where $[X^2]$ denotes
the coefficient of $X^2$.

Source: derived here. -/
lemma reducedExp_coeff_two : coeff 2 reducedExp = (1 / 6 : ℂ) := by
  norm_num [reducedExp, coeff_mk, Nat.factorial]

/-- In $\mathbb C[[X]]$, let $U=\sum_{n\ge0}X^n/(n+1)!$. Then $e^X-1=XU$.

Source: derived here. -/
lemma exp_sub_one_eq_X_mul_reducedExp :
    exp ℂ - 1 = X * reducedExp := by
  simpa [reducedExp, coeff_exp] using sub_const_eq_X_mul_shift (exp ℂ)

/-- For $a\in\mathbb C$, let $U_a=\sum_{n\ge0}a^nX^n/(n+1)!$ in $\mathbb C[[X]]$. Then
$e^{aX}-1=aXU_a$.

Source: derived here. -/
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

/-- For $a\in\mathbb C$, in $\mathbb C[[X]]$ put $U_a=\sum_{n\ge0}a^nX^n/(n+1)!$ and
$K_a=e^{aX}(U_a^{-1})^2$. The inverse is the formal-series unit inverse, since $U_a(0)=1$. Then
$K_aU_a^2=e^{aX}$.

Source: derived here. -/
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

/-- For $a\in\mathbb C$, in $\mathbb C[[X]]$ put $U_a=\sum_{n\ge0}a^nX^n/(n+1)!$ and
$K_a=e^{aX}(U_a^{-1})^2$. The inverse is the formal-series unit inverse, since $U_a(0)=1$. Then
$K_a(e^{aX}-1)^2=a^2X^2e^{aX}$ for every $a$, including $a=0$.

Source: derived here. -/
lemma cylinderCurrent_mul_scaledExp_sub_one_sq (a : ℂ) :
    cylinderCurrent a * (scaledExp a - 1) ^ 2 = C a ^ 2 * X ^ 2 * scaledExp a := by
  rw [scaledExp_sub_one, ← cylinderCurrent_mul_denominator a]
  ring

/-- For $a\in\mathbb C$, in $\mathbb C[[X]]$ put $U_a=\sum_{n\ge0}a^nX^n/(n+1)!$ and
$K_a=e^{aX}(U_a^{-1})^2$. The inverse is the formal-series unit inverse, since $U_a(0)=1$. At
$a=0$, $K_0=1$.

Source: derived here. -/
lemma cylinderCurrent_zero : cylinderCurrent 0 = 1 := by
  simp [cylinderCurrent, scaledExp, reducedExp_constantCoeff]

/-! ## B. Short-distance coefficients -/

/-- For $a\in\mathbb C$, in $\mathbb C[[X]]$ put $U_a=\sum_{n\ge0}a^nX^n/(n+1)!$ and
$K_a=e^{aX}(U_a^{-1})^2$. The inverse is the formal-series unit inverse, since $U_a(0)=1$. Then
$K_a(0)=1$.

Source: derived here. -/
lemma cylinderCurrent_constantCoeff (a : ℂ) : constantCoeff (cylinderCurrent a) = 1 := by
  simp [cylinderCurrent, scaledExp_constantCoeff, rescale_reducedExp_constantCoeff]

/-- For $a\in\mathbb C$, in $\mathbb C[[X]]$ put $U_a=\sum_{n\ge0}a^nX^n/(n+1)!$ and
$K_a=e^{aX}(U_a^{-1})^2$. The inverse is the formal-series unit inverse, since $U_a(0)=1$. Then
$[X]K_a=0$, where $[X]$ denotes the coefficient of $X$.

Source: derived here. -/
lemma cylinderCurrent_coeff_one (a : ℂ) : coeff 1 (cylinderCurrent a) = 0 := by
  rw [cylinderCurrent, coeff_one_mul, coeff_one_pow]
  norm_num [scaledExp_coeff_one, rescale_reducedExp_constantCoeff,
    rescale_reducedExp_inv_coeff_one, scaledExp_constantCoeff]
  ring

/-- For $a\in\mathbb C$, in $\mathbb C[[X]]$ put $U_a=\sum_{n\ge0}a^nX^n/(n+1)!$ and
$K_a=e^{aX}(U_a^{-1})^2$. The inverse is the formal-series unit inverse, since $U_a(0)=1$. Then
$[X^2]K_a=-a^2/12$, where $[X^2]$ denotes the coefficient of $X^2$.

Source: derived here. -/
theorem cylinderCurrent_coeff_two (a : ℂ) : coeff 2 (cylinderCurrent a) = -a ^ 2 / 12 := by
  have hdiag : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := rfl
  have hdiagOne : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
  norm_num [cylinderCurrent, scaledExp, pow_two, coeff_mul, hdiag, hdiagOne,
    coeff_rescale, coeff_exp,
    rescale_reducedExp_inv_coeff_zero, rescale_reducedExp_inv_coeff_one,
    rescale_reducedExp_inv_coeff_two]
  ring

/-- For $a\in\mathbb C$, in $\mathbb C[[X]]$ put $U_a=\sum_{n\ge0}a^nX^n/(n+1)!$ and
$K_a=e^{aX}(U_a^{-1})^2$. The inverse is the formal-series unit inverse, since $U_a(0)=1$. Put
$R_a=\sum_{n\ge0}([X^{n+2}]K_a)X^n$, where $[X^m]$ denotes a coefficient. This defines $R_a$.

Source: derived here. -/
noncomputable def currentRegularPart (a : ℂ) : PowerSeries ℂ :=
  mk fun n => coeff (n + 2) (cylinderCurrent a)

/-- For $a\in\mathbb C$, in $\mathbb C[[X]]$ put $U_a=\sum_{n\ge0}a^nX^n/(n+1)!$ and
$K_a=e^{aX}(U_a^{-1})^2$. The inverse is the formal-series unit inverse, since $U_a(0)=1$. Put
$R_a=\sum_{n\ge0}([X^{n+2}]K_a)X^n$, where $[X^m]$ denotes a coefficient. Then $K_a=1+X^2R_a$.

Source: derived here. -/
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

/-- For $a\in\mathbb C$, in $\mathbb C[[X]]$ put $U_a=\sum_{n\ge0}a^nX^n/(n+1)!$ and
$K_a=e^{aX}(U_a^{-1})^2$. The inverse is the formal-series unit inverse, since $U_a(0)=1$. Put
$R_a=\sum_{n\ge0}([X^{n+2}]K_a)X^n$, where $[X^m]$ denotes a coefficient. Then $R_a(0)=-a^2/12$.

Source: derived here. -/
lemma currentRegularPart_constantCoeff (a : ℂ) :
    constantCoeff (currentRegularPart a) = -a ^ 2 / 12 := by
  rw [← coeff_zero_eq_constantCoeff_apply, currentRegularPart, coeff_mk]
  exact cylinderCurrent_coeff_two a

/-- For $a\in\mathbb C$, in $\mathbb C[[X]]$ put $U_a=\sum_{n\ge0}a^nX^n/(n+1)!$ and
$K_a=e^{aX}(U_a^{-1})^2$. The inverse is the formal-series unit inverse, since $U_a(0)=1$. Put
$R_a=\sum_{n\ge0}([X^{n+2}]K_a)X^n$, where $[X^m]$ denotes a coefficient. Then
$\frac12R_a(0)=-a^2/24$ for every $a\in\mathbb C$.

Source: the general-scale formal coefficient calculation is derived here. The spatial-cylinder
scalar correction at $a=-i$ is stated in [David Tong, *String Theory* (§4.4.1, (4.33), p.
85)][tong2009stringcft], with central charge $1$ here. -/
theorem half_constantCoeff_currentRegularPart (a : ℂ) :
    (1 / 2 : ℂ) * constantCoeff (currentRegularPart a) =
    -a ^ 2 / 24 := by
  rw [currentRegularPart_constantCoeff]
  ring

/-! ## C. The formal Schwarzian calculation -/

/-- For $f\in\mathbb C[[X]]$, put
$S(f)=f\prime\prime\prime(f\prime)^{-1}-\frac32(f\prime\prime(f\prime)^{-1})^2$, with formal
derivatives. The inverse is the formal-series inverse, defined to be zero when its constant
coefficient is zero. This defines the series $S(f)$.

Source: [David Tong, *String Theory* (§4.4, (4.32), p. 84)][tong2009stringcft], for the
coordinate Schwarzian; the formal-series definition is adapted from [Fedor K. Popov, *LeanVOA:
Formal Schwarzian of the exponential coordinate*][popov2026schwarzian], declaration
VOA.schwarzian. -/
noncomputable def schwarzian (f : PowerSeries ℂ) : PowerSeries ℂ :=
  derivative (derivative (derivative f)) * (derivative f)⁻¹ -
    (3 / 2 : ℂ) • (derivative (derivative f) * (derivative f)⁻¹) ^ 2

/-- In $\mathbb C[[X]]$, this defines the series $f=e^X-1$.

Source: the formal coordinate is adapted from [Fedor K. Popov, *LeanVOA: Formal Schwarzian of
the exponential coordinate*][popov2026schwarzian], declaration VOA.expMinusOne. -/
noncomputable def expMinusOne : PowerSeries ℂ := exp ℂ - 1

/-- For $f=e^X-1\in\mathbb C[[X]]$, $f(0)=0$.

Source: derived here. -/
lemma constantCoeff_expMinusOne : constantCoeff expMinusOne = 0 := by
  simp [expMinusOne]

/-- For $f=e^X-1\in\mathbb C[[X]]$, $[X]f=1$, where $[X]$ denotes the coefficient of $X$.

Source: derived here. -/
lemma coeff_one_expMinusOne : coeff 1 expMinusOne = 1 := by
  simp [expMinusOne, coeff_exp]

/-- For $f=e^X-1\in\mathbb C[[X]]$, its formal derivative is $f\prime=e^X$.

Source: derived here. -/
lemma derivative_expMinusOne : derivative expMinusOne = exp ℂ := by
  simp [expMinusOne, derivative_exp]

/-- For $f\in\mathbb C[[X]]$, put
$S(f)=f\prime\prime\prime(f\prime)^{-1}-\frac32(f\prime\prime(f\prime)^{-1})^2$, with formal
derivatives. The inverse is the formal-series inverse, defined to be zero when its constant
coefficient is zero. For $f=e^X-1$, $S(f)$ is the constant series $-1/2$.

Source: adapted from [Fedor K. Popov, *LeanVOA: Formal Schwarzian of the exponential
coordinate*][popov2026schwarzian], declaration VOA.schwarzian_expMinusOne; credit also to the
LeanVOA project of Fedor K. Popov and Leonardo Rastelli. -/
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

/-- For $a\in\mathbb C$, in $\mathbb C[[X]]$ put $U_a=\sum_{n\ge0}a^nX^n/(n+1)!$ and
$K_a=e^{aX}(U_a^{-1})^2$. The inverse is the formal-series unit inverse, since $U_a(0)=1$. Put
$R_a=\sum_{n\ge0}([X^{n+2}]K_a)X^n$, where $[X^m]$ denotes a coefficient. For $f\in\mathbb
C[[X]]$, put $S(f)=f\prime\prime\prime(f\prime)^{-1}-\frac32(f\prime\prime(f\prime)^{-1})^2$,
with formal derivatives. The inverse is the formal-series inverse, defined to be zero when its
constant coefficient is zero. At $a=1$ and $f=e^X-1$, $\frac12R_1(0)=\frac1{12}S(f)(0)$.

Source: the formal coefficient identification is derived here; [David Tong, *String Theory*
(§4.4, (4.31)–(4.32), p. 84; §4.4.1, (4.33), p. 85)][tong2009stringcft] gives the coordinate-
stress convention, and the exponential Schwarzian is adapted from [Fedor K. Popov, *LeanVOA:
Formal Schwarzian of the exponential coordinate*][popov2026schwarzian], declaration
VOA.schwarzian_expMinusOne. -/
theorem half_constantCoeff_currentRegularPart_eq_schwarzian :
    (1 / 2 : ℂ) * constantCoeff (currentRegularPart 1) =
      (1 / 12 : ℂ) * constantCoeff (schwarzian expMinusOne) := by
  rw [half_constantCoeff_currentRegularPart, schwarzian_expMinusOne]
  norm_num

end ConformalFieldTheory
