/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Projectivization.Basic


/-!
# Hermitian parametrisation of real Minkowski space

With `x^{AA'} = (1 / √2) !![t + z, x + i y; x - i y, t - z]`, this module proves that the matrix
is Hermitian, that every Hermitian matrix arises from exactly one `(t, x, y, z)`, and that
`2 det (x^{AA'}) = t² - x² - y² - z²`.

Sources: R. Penrose, *Twistor algebra*, Journal of Mathematical Physics 8 (1967), 345–366;
R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2: Spinor and Twistor Methods in
Space-Time Geometry*, Cambridge University Press, 1986, Chapter 6; S. A. Huggett and K. P. Tod,
*An Introduction to Twistor Theory*, 2nd edition, Cambridge University Press, 1994;
M. Atiyah, M. Dunajski and L. J. Mason, *Twistor theory at fifty: from contour integrals to
twistor strings*, Proceedings of the Royal Society A 473 (2017), 20170530, Section 2.1,
eq. (2.7) (the incidence relation); M. Dunajski, *Twistor theory and differential equations*,
Journal of Physics A 42 (2009), 404004, eq. (1.4).
-/

@[expose] public section

namespace MathlibExt.Physics

open Matrix

/-- The cast of `√2` to `ℂ` is nonzero. -/
private theorem sqrt2_cast_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast Real.sqrt_ne_zero'.mpr (show (0 : ℝ) < 2 by norm_num)

/-- The cast of `√2` to `ℂ` cancels its inverse on the left. -/
private theorem sqrt2_inv_mul :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ) = 1 :=
  inv_mul_cancel₀ sqrt2_cast_ne

/-- The square of the cast of `√2` to `ℂ` is `2`. -/
private theorem sqrt2_cast_sq : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

/-- The normalisation factor `(√2 : ℂ)⁻¹` is self-adjoint. -/
private theorem sqrt2_inv_selfAdjoint :
    IsSelfAdjoint (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ := by
  have h : star ((Real.sqrt 2 : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  unfold IsSelfAdjoint
  rw [star_inv₀, h]

/-- The unscaled template matrix is Hermitian. -/
private theorem inner_isHermitian (t x y z : ℝ) :
    (!![(t : ℂ) + z, x + y * Complex.I; x - y * Complex.I, t - z] :
      Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, Complex.conj_ofReal, Complex.conj_I, star_add,
      star_mul, star_sub] <;>
    ring

/-- The scaled template matrix is Hermitian. -/
private theorem scaled_isHermitian (t x y z : ℝ) :
    ((((Real.sqrt 2 : ℝ) : ℂ))⁻¹ •
      (!![(t : ℂ) + z, x + y * Complex.I; x - y * Complex.I, t - z] :
        Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian :=
  (inner_isHermitian t x y z).smul sqrt2_inv_selfAdjoint

/-- The determinant of the unscaled template matrix is the Minkowski norm. -/
private theorem inner_det (t x y z : ℝ) :
    ((t : ℂ) + z) * (t - z) - (x + y * Complex.I) * (x - y * Complex.I)
      = ((t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 : ℝ) : ℂ) := by
  have hI : (Complex.I : ℂ) ^ 2 + 1 = 0 := by
    rw [sq, Complex.I_mul_I]
    ring
  push_cast
  linear_combination (y : ℂ) ^ 2 * hI

/-- If `2 * c ^ 2 = 1` and `D = R` in `ℂ`, then `2 * (c ^ 2 * D) = R`. -/
private theorem scale_det_eq (c D R : ℂ) (h2c : 2 * c ^ 2 = 1) (hM : D = R) :
    2 * (c ^ 2 * D) = R := by
  rw [← hM]
  linear_combination D * h2c

/-- Twice the determinant of the scaled matrix is the Minkowski norm. -/
private theorem scaled_det (t x y z : ℝ) :
    2 * (((((Real.sqrt 2 : ℝ) : ℂ))⁻¹ •
      (!![(t : ℂ) + z, x + y * Complex.I; x - y * Complex.I, t - z] :
        Matrix (Fin 2) (Fin 2) ℂ))).det
      = ((t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 : ℝ) : ℂ) := by
  have h2c : (2 : ℂ) * ((((Real.sqrt 2 : ℝ) : ℂ))⁻¹) ^ 2 = 1 := by
    rw [inv_pow, sqrt2_cast_sq]
    exact mul_inv_cancel₀ (by norm_num)
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two_of]
  exact scale_det_eq _ _ _ h2c (inner_det t x y z)

/-- Every Hermitian matrix is in the image of the parametrisation. -/
private theorem exists_tuple (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : X.IsHermitian) :
    ∃ T Xx Y Z : ℝ, X = (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ •
      (!![(T : ℂ) + Z, Xx + Y * Complex.I; Xx - Y * Complex.I, T - Z] :
        Matrix (Fin 2) (Fin 2) ℂ) := by
  have h10 : star (X 0 1) = X 1 0 := hX.apply 1 0
  have re00 : ((X 0 0).re : ℂ) = X 0 0 :=
    Complex.conj_eq_iff_re.mp (hX.apply 0 0)
  have re11 : ((X 1 1).re : ℂ) = X 1 1 :=
    Complex.conj_eq_iff_re.mp (hX.apply 1 1)
  have e00 : X 0 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      (((Real.sqrt 2 * ((X 0 0).re + (X 1 1).re) / 2 : ℝ) : ℂ) +
        ((Real.sqrt 2 * ((X 0 0).re - (X 1 1).re) / 2 : ℝ) : ℂ)) := by
    conv_lhs => rw [← re00]
    push_cast
    linear_combination (-((X 0 0).re : ℂ)) * sqrt2_inv_mul
  have e01 : X 0 1 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      (((Real.sqrt 2 * (X 0 1).re : ℝ) : ℂ) +
        ((Real.sqrt 2 * (X 0 1).im : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.re_add_im (X 0 1)]
    push_cast
    linear_combination
      (-(((X 0 1).re : ℂ) + ((X 0 1).im : ℂ) * Complex.I)) * sqrt2_inv_mul
  have e11 : X 1 1 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      (((Real.sqrt 2 * ((X 0 0).re + (X 1 1).re) / 2 : ℝ) : ℂ) -
        ((Real.sqrt 2 * ((X 0 0).re - (X 1 1).re) / 2 : ℝ) : ℂ)) := by
    conv_lhs => rw [← re11]
    push_cast
    linear_combination (-((X 1 1).re : ℂ)) * sqrt2_inv_mul
  have e10 : X 1 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      (((Real.sqrt 2 * (X 0 1).re : ℝ) : ℂ) -
        ((Real.sqrt 2 * (X 0 1).im : ℝ) : ℂ) * Complex.I) := by
    have hx : star ((Real.sqrt 2 * (X 0 1).re : ℝ) : ℂ) =
        ((Real.sqrt 2 * (X 0 1).re : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    have hy : star ((Real.sqrt 2 * (X 0 1).im : ℝ) : ℂ) =
        ((Real.sqrt 2 * (X 0 1).im : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    have hI : star Complex.I = -Complex.I := Complex.conj_I
    have hc : star (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ = (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ :=
      sqrt2_inv_selfAdjoint
    have hstar : star (X 0 1) =
        star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt 2 * (X 0 1).re : ℝ) : ℂ) +
            ((Real.sqrt 2 * (X 0 1).im : ℝ) : ℂ) * Complex.I)) :=
      congrArg star e01
    rw [h10] at hstar
    have hstar_eq : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt 2 * (X 0 1).re : ℝ) : ℂ) +
            ((Real.sqrt 2 * (X 0 1).im : ℝ) : ℂ) * Complex.I)) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt 2 * (X 0 1).re : ℝ) : ℂ) -
            ((Real.sqrt 2 * (X 0 1).im : ℝ) : ℂ) * Complex.I) := by
      rw [star_mul, star_add, star_mul, hx, hy, hI, hc]
      ring
    rw [hstar_eq] at hstar
    exact hstar
  refine ⟨Real.sqrt 2 * ((X 0 0).re + (X 1 1).re) / 2,
    Real.sqrt 2 * (X 0 1).re, Real.sqrt 2 * (X 0 1).im,
    Real.sqrt 2 * ((X 0 0).re - (X 1 1).re) / 2, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Matrix.smul_apply, smul_eq_mul]
    exact e00
  · simp only [Matrix.smul_apply, smul_eq_mul]
    exact e01
  · simp only [Matrix.smul_apply, smul_eq_mul]
    exact e10
  · simp only [Matrix.smul_apply, smul_eq_mul]
    exact e11

/-- The parametrisation is injective. -/
private theorem mu_eq_imp (T Xx Y Z t x y z : ℝ)
    (h : ((((Real.sqrt 2 : ℝ) : ℂ))⁻¹ •
      (!![(T : ℂ) + Z, Xx + Y * Complex.I; Xx - Y * Complex.I, T - Z] :
        Matrix (Fin 2) (Fin 2) ℂ)) =
      ((((Real.sqrt 2 : ℝ) : ℂ))⁻¹ •
      (!![(t : ℂ) + z, x + y * Complex.I; x - y * Complex.I, t - z] :
        Matrix (Fin 2) (Fin 2) ℂ))) :
    T = t ∧ Xx = x ∧ Y = y ∧ Z = z := by
  have hc : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero sqrt2_cast_ne
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) h
  simp only [Matrix.smul_apply, smul_eq_mul] at h00 h01 h11
  have g00 := mul_left_cancel₀ hc h00
  have g01 := mul_left_cancel₀ hc h01
  have g11 := mul_left_cancel₀ hc h11
  have g00' : T + Z = t + z := by
    have h2 : ((T + Z : ℝ) : ℂ) = ((t + z : ℝ) : ℂ) := by
      rw [Complex.ofReal_add, Complex.ofReal_add]
      exact g00
    exact Complex.ofReal_inj.mp h2
  have g11' : T - Z = t - z := by
    have h2 : ((T - Z : ℝ) : ℂ) = ((t - z : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_sub]
      exact g11
    exact Complex.ofReal_inj.mp h2
  have hre := congrArg Complex.re g01
  have him := congrArg Complex.im g01
  have hXx : Xx = x := by simpa using hre
  have hYy : Y = y := by simpa using him
  have hT : T = t := by linarith
  have hZ : Z = z := by linarith
  exact ⟨hT, hXx, hYy, hZ⟩

/-- **Hermitian parametrisation of real Minkowski space.** With
`x^{AA'} = (1 / √2) !![t + z, x + i y; x - i y, t - z]`, this matrix is Hermitian, every
Hermitian matrix (point of real Minkowski space `𝕄`) arises from exactly one `(t, x, y, z)`, and
`2 det (x^{AA'}) = t² - x² - y² - z²`.

Sources: R. Penrose, *Twistor algebra*, Journal of Mathematical Physics 8 (1967), 345–366;
R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2: Spinor and Twistor Methods in
Space-Time Geometry*, Cambridge University Press, 1986, Chapter 6; S. A. Huggett and K. P. Tod,
*An Introduction to Twistor Theory*, 2nd edition, Cambridge University Press, 1994;
M. Atiyah, M. Dunajski and L. J. Mason, *Twistor theory at fifty: from contour integrals to
twistor strings*, Proceedings of the Royal Society A 473 (2017), 20170530, Section 2.1,
eq. (2.7) (the incidence relation); M. Dunajski, *Twistor theory and differential equations*,
Journal of Physics A 42 (2009), 404004, eq. (1.4). -/
public theorem minkowski_hermitian_parametrisation :
    let μ : ℝ → ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t x y z =>
      ((Real.sqrt 2 : ℂ))⁻¹ • !![(t : ℂ) + z, x + y * Complex.I; x - y * Complex.I, t - z]
    (∀ t x y z : ℝ, (μ t x y z).IsHermitian ∧
      2 * (μ t x y z).det = ((t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 : ℝ) : ℂ)) ∧
    ∀ X : Matrix (Fin 2) (Fin 2) ℂ, X.IsHermitian →
      ∃! v : ℝ × ℝ × ℝ × ℝ, X = μ v.1 v.2.1 v.2.2.1 v.2.2.2
    := by
  refine ⟨fun t x y z => ⟨scaled_isHermitian t x y z, scaled_det t x y z⟩, ?_⟩
  intro X hX
  obtain ⟨T, Xx, Y, Z, hv⟩ := exists_tuple X hX
  refine ⟨(T, Xx, Y, Z), hv, ?_⟩
  intro w hw
  obtain ⟨t, x, y, z⟩ := w
  have hmeq : ((((Real.sqrt 2 : ℝ) : ℂ))⁻¹ •
        (!![(T : ℂ) + Z, Xx + Y * Complex.I; Xx - Y * Complex.I, T - Z] :
          Matrix (Fin 2) (Fin 2) ℂ)) =
      ((((Real.sqrt 2 : ℝ) : ℂ))⁻¹ •
        (!![(t : ℂ) + z, x + y * Complex.I; x - y * Complex.I, t - z] :
          Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [← hv, hw]
  obtain ⟨hT, hXx, hYy, hZ⟩ := mu_eq_imp T Xx Y Z t x y z hmeq
  simp only [Prod.mk.injEq]
  exact ⟨hT.symm, hXx.symm, hYy.symm, hZ.symm⟩

end MathlibExt.Physics
