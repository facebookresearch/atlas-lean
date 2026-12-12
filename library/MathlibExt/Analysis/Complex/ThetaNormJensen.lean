/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.NormalizedThetaJensen
public import MathlibExt.LinearAlgebra.Matrix.PosDef.PeriodizedGaussian

/-!
# Jensen's inequality and Parseval's formula for the norm of the theta function

Let `τ` be in the Siegel upper half space `𝔖_g`, `Y = Im τ`, and
`‖s‖(z) = (det Y)^{1/4} exp(-π ᵗw Y⁻¹ w) |θ_τ(z)|` (`w = Im z`) the norm of the theta function
(`Siegel.thetaNorm`). For `y ∈ ℝ^g`, the integral of `x ↦ log ‖s‖²(x + τ y)` over `F = [0, 1]^g`,
with values in `[-∞, +∞)`, is at most `log f_Y(2; y)`, where
`f_Y(t; x) = √(det Y) ∑_{m ∈ ℤ^g} exp(-π t ᵗ(x - m) Y (x - m))` is the periodized Gaussian
(`Siegel.integral_log_thetaNorm_sq_add_mulVec_le`).

The logarithm is `ENNReal.log`, with values in `EReal` and `log 0 = -∞`, as in
`Siegel.integral_log_enorm_normalizedTheta_nonpos`: the integral of a function `ℓ` with values in
`[-∞, +∞)` is `∫ ℓ⁺ - ∫ ℓ⁻`, with `ℓ⁺ = ℓ.toENNReal` and `ℓ⁻ = (-ℓ).toENNReal`, defined when
`∫ ℓ⁺ < ∞`.

## Proof

Parseval's formula is `∫_F ‖s‖²(x + τ y) dx = f_Y(2; y)`, from
`Siegel.integral_pi_Ico_norm_sq_normalizedTheta` and
`Siegel.thetaNorm_sq_eq_two_rpow_mul_norm_sq_normalizedTheta`, the cube `[0, 1)^g` differing from
`F` by a null set. Jensen's inequality for the concave logarithm and the probability measure `dx`
on `F` is used in its tangent-line form: with `c = f_Y(2; y) > 0`,
`log t ≤ log c + t / c - 1` for `t ≥ 0` (`log 0 = -∞`), and the right side integrates to `log c`.
-/

open Complex Matrix MeasureTheory
open scoped Real

namespace Siegel

variable {g : ℕ}

/- The series `∑ₙ exp(-2π ᵗ(p + n) Y (p + n))` converges, by comparison with the terms of the
normalized theta function, whose absolute values are at most `1`. -/
private lemma summable_exp_neg_two_pi_mul {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) (p : Fin g → ℝ) :
    Summable fun n : Fin g → ℤ ↦ Real.exp (-2 * π * ((p + fun i ↦ (n i : ℝ)) ⬝ᵥ (τ.map im) *ᵥ
      (p + fun i ↦ (n i : ℝ)))) := by
  refine (summable_norm_normalizedThetaTerm hτ p 0).of_nonneg_of_le
    (fun n ↦ (Real.exp_pos _).le) fun n ↦ ?_
  rw [← norm_sq_normalizedThetaTerm τ p 0 n, sq]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [norm_normalizedThetaTerm, Real.exp_le_one_iff]
  have := hτ.2.posSemidef.dotProduct_mulVec_nonneg (p + fun i ↦ (n i : ℝ))
  simp only [star_trivial] at this
  nlinarith [Real.pi_pos]

/- Parseval's formula on the fibre: `∫_{[0, 1]^g} ‖s‖²(x + τ y) dx = f_Y(2; y)`, and
`f_Y(2; y) > 0`. -/
private lemma integral_thetaNorm_sq_add_mulVec {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) (y : Fin g → ℝ) :
    ∫ x in Set.Icc (0 : Fin g → ℝ) 1, thetaNorm τ (ofReal ∘ x + τ *ᵥ (ofReal ∘ y)) ^ 2 =
        √((τ.map im).det) * ∑' m : Fin g → ℤ,
          Real.exp (-π * 2 * ((y - Int.cast ∘ m) ⬝ᵥ (τ.map im) *ᵥ (y - Int.cast ∘ m))) ∧
      0 < √((τ.map im).det) * ∑' m : Fin g → ℤ,
          Real.exp (-π * 2 * ((y - Int.cast ∘ m) ⬝ᵥ (τ.map im) *ᵥ (y - Int.cast ∘ m))) := by
  have hY : 0 < (τ.map im).det := hτ.2.det_pos
  have hsum : ∑' n : Fin g → ℤ, Real.exp (-2 * π * ((y + fun i ↦ (n i : ℝ)) ⬝ᵥ (τ.map im) *ᵥ
        (y + fun i ↦ (n i : ℝ)))) =
      ∑' m : Fin g → ℤ,
        Real.exp (-π * 2 * ((y - Int.cast ∘ m) ⬝ᵥ (τ.map im) *ᵥ (y - Int.cast ∘ m))) := by
    rw [← (Equiv.neg (Fin g → ℤ)).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    have h : (y + fun i ↦ (((Equiv.neg (Fin g → ℤ)) m) i : ℝ)) = y - Int.cast ∘ m := by
      ext i
      simp [sub_eq_add_neg]
    rw [h]
    ring_nf
  have hpos : 0 < ∑' n : Fin g → ℤ, Real.exp (-2 * π * ((y + fun i ↦ (n i : ℝ)) ⬝ᵥ
      (τ.map im) *ᵥ (y + fun i ↦ (n i : ℝ)))) :=
    (summable_exp_neg_two_pi_mul hτ y).tsum_pos (fun _ ↦ (Real.exp_pos _).le) 0
      (Real.exp_pos _)
  have hconst : (2 : ℝ) ^ (-(g : ℝ) / 2) * (((2 : ℝ) • τ.map im).det ^ (1 / 4 : ℝ)) ^ 2 =
      √((τ.map im).det) := by
    rw [det_smul, Fintype.card_fin, ← Real.rpow_natCast (_ ^ (1 / 4 : ℝ)) 2,
      ← Real.rpow_mul (by positivity), Real.mul_rpow (by positivity) hY.le,
      ← Real.rpow_natCast (2 : ℝ) g, ← Real.rpow_mul (by norm_num), ← mul_assoc,
      ← Real.rpow_add (by norm_num), Real.sqrt_eq_rpow]
    norm_num
    ring_nf
    simp
  have hcube : (Set.univ.pi fun _ : Fin g ↦ Set.Ico (0 : ℝ) 1) =ᵐ[volume]
      Set.Icc (0 : Fin g → ℝ) 1 :=
    Measure.univ_pi_Ico_ae_eq_Icc
  refine ⟨?_, by rw [← hsum]; exact mul_pos (Real.sqrt_pos.2 hY) hpos⟩
  rw [← setIntegral_congr_set hcube]
  simp_rw [thetaNorm_sq_eq_two_rpow_mul_norm_sq_normalizedTheta hτ,
    add_comm (ofReal ∘ _) (τ *ᵥ (ofReal ∘ y))]
  rw [integral_const_mul, integral_pi_Ico_norm_sq_normalizedTheta hτ y, ← mul_assoc, hconst,
    hsum]

/- Jensen's inequality for the logarithm with values in `[-∞, +∞)`, in its tangent-line form: if
`t ≥ 0` is integrable over a set `S` of measure `1` with `∫_S t = c > 0`, then
`∫_S (log t)⁺ < ∞` and `∫_S (log t)⁺ - ∫_S (log t)⁻ ≤ log c`. -/
private lemma lintegral_log_sub_le {S : Set (Fin g → ℝ)} (t : (Fin g → ℝ) → ℝ)
    (ht0 : ∀ x, 0 ≤ t x) (htint : IntegrableOn t S) (hvol : volume S = 1) {c : ℝ}
    (hc : 0 < c) (hint : ∫ x in S, t x = c) :
    ∫⁻ x in S, (ENNReal.log (ENNReal.ofReal (t x))).toENNReal < ⊤ ∧
      ((∫⁻ x in S, (ENNReal.log (ENNReal.ofReal (t x))).toENNReal : ENNReal) : EReal) -
        ((∫⁻ x in S, (-ENNReal.log (ENNReal.ofReal (t x))).toENNReal : ENNReal) : EReal) ≤
        (Real.log c : EReal) := by
  have hfin : IsFiniteMeasure (volume.restrict S) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, hvol]
    exact ENNReal.one_lt_top
  set u : (Fin g → ℝ) → ℝ := fun x ↦ Real.log c + (t x / c - 1) with hu
  have hint' : IntegrableOn (fun x ↦ t x / c - 1) S :=
    (htint.div_const c).sub (integrable_const 1)
  have huint : IntegrableOn u S := (integrable_const (Real.log c)).add hint'
  have hureal : (volume.restrict S).real Set.univ = 1 := by
    rw [measureReal_def, Measure.restrict_apply_univ, hvol, ENNReal.toReal_one]
  have hu_eq : ∫ x in S, u x = Real.log c := by
    rw [hu, integral_add (integrable_const _) hint', integral_sub (htint.div_const c)
      (integrable_const 1), integral_div, hint, integral_const, integral_const, hureal,
      div_self hc.ne']
    simp
  have hle : ∀ x, ENNReal.log (ENNReal.ofReal (t x)) ≤ (u x : EReal) := by
    intro x
    rcases (ht0 x).eq_or_lt with h0 | hpos
    · rw [← h0, ENNReal.ofReal_zero, ENNReal.log_zero]
      exact bot_le
    · rw [ENNReal.log_ofReal_of_pos hpos, EReal.coe_le_coe_iff]
      have h := Real.log_le_sub_one_of_pos (div_pos hpos hc)
      rw [Real.log_div hpos.ne' hc.ne'] at h
      simp only [hu]
      linarith
  have hpos_le : ∀ x, (ENNReal.log (ENNReal.ofReal (t x))).toENNReal ≤ ENNReal.ofReal (u x) :=
    fun x ↦ by simpa [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal (hle x)
  have hneg_le : ∀ x, ENNReal.ofReal (-u x) ≤ (-ENNReal.log (ENNReal.ofReal (t x))).toENNReal :=
    fun x ↦ by
      simpa [← EReal.coe_neg, EReal.toENNReal_coe] using
        EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (hle x))
  have hP : ∫⁻ x in S, ENNReal.ofReal (u x) < ⊤ := huint.lintegral_lt_top
  have hN : ∫⁻ x in S, ENNReal.ofReal (-u x) < ⊤ := huint.neg.lintegral_lt_top
  refine ⟨(lintegral_mono hpos_le).trans_lt hP, ?_⟩
  calc ((∫⁻ x in S, (ENNReal.log (ENNReal.ofReal (t x))).toENNReal : ENNReal) : EReal) -
        ((∫⁻ x in S, (-ENNReal.log (ENNReal.ofReal (t x))).toENNReal : ENNReal) : EReal)
      ≤ ((∫⁻ x in S, ENNReal.ofReal (u x) : ENNReal) : EReal) -
          ((∫⁻ x in S, ENNReal.ofReal (-u x) : ENNReal) : EReal) :=
        EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.2 (lintegral_mono hpos_le))
          (EReal.coe_ennreal_le_coe_ennreal_iff.2 (lintegral_mono hneg_le))
    _ = ((∫ x in S, u x : ℝ) : EReal) := by
        rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part huint, EReal.coe_sub,
          EReal.coe_ennreal_toReal hP.ne, EReal.coe_ennreal_toReal hN.ne]
    _ = (Real.log c : EReal) := by rw [hu_eq]

/-- **Jensen's inequality and Parseval's formula for the norm of the theta function.** Let
`τ` be a symmetric complex `g × g` matrix whose imaginary part `Y = Im τ` is positive definite
(`τ ∈ Siegel.upperHalfSpace g`), and
`‖s‖(z) = (det Y)^{1/4} exp(-π ᵗw Y⁻¹ w) |θ_τ(z)|`, with `w = Im z` and
`θ_τ(z) = ∑_{n ∈ ℤ^g} exp(iπ ᵗn τ n + 2iπ ᵗn z)` (`Siegel.thetaNorm`). Let
`f_Y(t; x) = √(det Y) ∑_{m ∈ ℤ^g} exp(-π t ᵗ(x - m) Y (x - m))` be the periodized Gaussian of
`Y` (`Matrix.PosDef.periodizedGaussian`), `ν` the Lebesgue measure on `ℝ^g` and `F = [0, 1]^g`.
Then for every `y ∈ ℝ^g`

$$\int_F \log \lVert s \rVert^2(x + \tau y) \, d\nu(x) \le \log f_Y(2; y),$$

the left side being defined in `[-∞, +∞)`, as the integrand is bounded above.

In Lean, `log ‖s‖²(x + τ y)` is `ℓ(x) = ENNReal.log ‖s‖²(x + τ y)`, with values in `EReal` and
`log 0 = -∞`. The statement has three parts: `ℓ` is bounded above; its positive part
`ℓ⁺ = ℓ.toENNReal` has finite integral over `F`; and the integral `∫_F ℓ⁺ - ∫_F ℓ⁻`, with
`ℓ⁻ = (-ℓ).toENNReal`, is at most `log f_Y(2; y)`, with `f_Y(2; y)` written
`hτ.2.periodizedGaussian 2 y` for the positive definiteness `hτ.2` of `Y`.

Jensen's inequality for the concave logarithm and the probability measure `ν` on `F`, in the
tangent-line form `log t ≤ log c + t / c - 1` at `c = f_Y(2; y)`, gives the bound by
`log ∫_F ‖s‖²(x + τ y) dν(x)`, and Parseval's formula
`∫_F ‖s‖²(x + τ y) dν(x) = f_Y(2; y)` follows from `Siegel.integral_pi_Ico_norm_sq_normalizedTheta`
and `Siegel.thetaNorm_sq_eq_two_rpow_mul_norm_sq_normalizedTheta`. The upper bound of `ℓ` comes
from `Siegel.exists_log_enorm_normalizedTheta_mulVec_add_le`.

Source: P. Autissier, *Un lemme matriciel effectif*, read in arXiv:1104.5644v1, §3.2, p. 5 (the
theta function and the metric `‖s‖`) and p. 6 (the inequality, by Jensen's inequality and
Parseval's formula, for `y ∈ F`; the same computation holds for every `y`), with the periodized
Gaussian `f_Y` of p. 3. -/
public theorem integral_log_thetaNorm_sq_add_mulVec_le {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) (y : Fin g → ℝ) :
    (∃ C : ℝ, ∀ x : Fin g → ℝ,
      ENNReal.log (ENNReal.ofReal (thetaNorm τ (ofReal ∘ x + τ *ᵥ (ofReal ∘ y)) ^ 2)) ≤ C) ∧
    ∫⁻ x in Set.Icc (0 : Fin g → ℝ) 1,
        (ENNReal.log (ENNReal.ofReal
          (thetaNorm τ (ofReal ∘ x + τ *ᵥ (ofReal ∘ y)) ^ 2))).toENNReal < ⊤ ∧
    ((∫⁻ x in Set.Icc (0 : Fin g → ℝ) 1,
        (ENNReal.log (ENNReal.ofReal
          (thetaNorm τ (ofReal ∘ x + τ *ᵥ (ofReal ∘ y)) ^ 2))).toENNReal : ENNReal) : EReal) -
      ((∫⁻ x in Set.Icc (0 : Fin g → ℝ) 1,
        (-ENNReal.log (ENNReal.ofReal
          (thetaNorm τ (ofReal ∘ x + τ *ᵥ (ofReal ∘ y)) ^ 2))).toENNReal : ENNReal) : EReal) ≤
      (Real.log (hτ.2.periodizedGaussian 2 y) : EReal) := by
  have ht_eq : ∀ x : Fin g → ℝ, thetaNorm τ (ofReal ∘ x + τ *ᵥ (ofReal ∘ y)) ^ 2 =
      (2 : ℝ) ^ (-(g : ℝ) / 2) * ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ y) + ofReal ∘ x)‖ ^ 2 :=
    fun x ↦ by rw [thetaNorm_sq_eq_two_rpow_mul_norm_sq_normalizedTheta hτ, add_comm]
  have htcont : Continuous fun x : Fin g → ℝ ↦
      thetaNorm τ (ofReal ∘ x + τ *ᵥ (ofReal ∘ y)) ^ 2 := by
    simp_rw [ht_eq]
    exact continuous_const.mul (((continuous_normalizedTheta_mulVec_add hτ).comp
      (continuous_const.prodMk continuous_id)).norm.pow 2)
  have hvol : volume (Set.Icc (0 : Fin g → ℝ) 1) = 1 := by
    simp [Real.volume_Icc_pi]
  obtain ⟨hint, hc⟩ := integral_thetaNorm_sq_add_mulVec hτ y
  obtain ⟨hfin, hjensen⟩ := lintegral_log_sub_le _ (fun x ↦ sq_nonneg _)
    (htcont.continuousOn.integrableOn_compact isCompact_Icc) hvol hc hint
  refine ⟨?_, hfin, hjensen⟩
  obtain ⟨C, hC⟩ := exists_log_enorm_normalizedTheta_mulVec_add_le hτ
  refine ⟨Real.log ((2 : ℝ) ^ (-(g : ℝ) / 2) * Real.exp C ^ 2), fun x ↦ ?_⟩
  rcases (sq_nonneg (thetaNorm τ (ofReal ∘ x + τ *ᵥ (ofReal ∘ y)))).eq_or_lt with h0 | hpos
  · rw [← h0, ENNReal.ofReal_zero, ENNReal.log_zero]
    exact bot_le
  · rw [ENNReal.log_ofReal_of_pos hpos, EReal.coe_le_coe_iff]
    refine Real.log_le_log hpos ?_
    rw [ht_eq]
    have hF : ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ y) + ofReal ∘ x)‖ ≤ Real.exp C := by
      have h := hC y x
      rcases (norm_nonneg (normalizedTheta τ (τ *ᵥ (ofReal ∘ y) + ofReal ∘ x))).eq_or_lt with
        hz | hp
      · rw [← hz]
        exact (Real.exp_pos C).le
      · rw [← ofReal_norm, ENNReal.log_ofReal_of_pos hp, EReal.coe_le_coe_iff] at h
        exact (Real.log_le_iff_le_exp hp).1 h
    gcongr

end Siegel
