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
  let A := (Real.sqrt 2 : ℂ) • X
  have hA : A.IsHermitian := hX.smul (Complex.conj_ofReal (Real.sqrt 2))
  have hdiag (i : Fin 2) : ((A i i).re : ℂ) = A i i :=
    Complex.conj_eq_iff_re.mp (hA.apply i i)
  let t := ((A 0 0).re + (A 1 1).re) / 2
  let z := ((A 0 0).re - (A 1 1).re) / 2
  refine ⟨t, (A 0 1).re, (A 0 1).im, z, (eq_inv_smul_iff₀ sqrt2_cast_ne).mpr ?_⟩
  have h01 := (Complex.re_add_im (A 0 1)).symm
  ext i j
  fin_cases i <;> fin_cases j
  · change A 0 0 = (t : ℂ) + z
    rw [← Complex.ofReal_add, show t + z = (A 0 0).re by unfold t z; ring, hdiag]
  · exact h01
  · have hμ := inner_isHermitian t (A 0 1).re (A 0 1).im z
    exact (hA.apply 1 0).symm.trans ((congrArg star h01).trans (hμ.apply 1 0))
  · change A 1 1 = (t : ℂ) - z
    rw [← Complex.ofReal_sub, show t - z = (A 1 1).re by unfold t z; ring, hdiag]

/-- The parametrisation is injective. -/
private theorem mu_eq_imp (T Xx Y Z t x y z : ℝ)
    (h : ((((Real.sqrt 2 : ℝ) : ℂ))⁻¹ •
      (!![(T : ℂ) + Z, Xx + Y * Complex.I; Xx - Y * Complex.I, T - Z] :
        Matrix (Fin 2) (Fin 2) ℂ)) =
      ((((Real.sqrt 2 : ℝ) : ℂ))⁻¹ •
      (!![(t : ℂ) + z, x + y * Complex.I; x - y * Complex.I, t - z] :
        Matrix (Fin 2) (Fin 2) ℂ))) :
    T = t ∧ Xx = x ∧ Y = y ∧ Z = z := by
  rw [smul_right_inj (inv_ne_zero sqrt2_cast_ne), ← Matrix.ext_iff] at h
  have h00 : T + Z = t + z := congrArg Complex.re (h 0 0)
  have h11 : T - Z = t - z := congrArg Complex.re (h 1 1)
  obtain ⟨hx, hy⟩ : Xx = x ∧ Y = y := by simpa [Complex.ext_iff] using h 0 1
  exact ⟨by linarith, hx, hy, by linarith⟩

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
