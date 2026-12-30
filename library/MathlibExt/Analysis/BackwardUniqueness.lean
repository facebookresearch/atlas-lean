/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SymmetricEnergy
import MathlibExt.Analysis.Frequency
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Backward uniqueness for a path with a symmetric principal part -/

namespace MathlibExt.Analysis.SymmetricEnergy

open MeasureTheory Set Filter
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma frequency_square (x y a : E) (q : ℝ) (hx : ⟪a, x⟫ = q * ‖x‖ ^ 2) :
    2 * ⟪a, y⟫ - q * (2 * ⟪x, y⟫) ≤ ‖y + a‖ ^ 2 / 2 := by
  have h := sq_nonneg ‖y - a + (2 * q) • x‖
  rw [norm_add_sq_real, norm_sub_sq_real, inner_sub_left, real_inner_smul_right,
    real_inner_smul_right, hx, real_inner_comm x y, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs] at h
  rw [norm_add_sq_real, real_inner_comm y a]
  nlinarith

private lemma log_bounds (x y a : E) {b : ℝ} (he : 0 < ‖x‖ ^ 2)
    (ha : ‖x‖ ^ 2 ≤ ⟪a, x⟫) (hr : ‖y + a‖ ^ 2 ≤ b * ⟪a, x⟫) :
    (2 * ⟪a, y⟫) / ⟪a, x⟫ - (2 * ⟪x, y⟫) / ‖x‖ ^ 2 ≤ b ∧
      -(2 * ⟪x, y⟫ / ‖x‖ ^ 2) ≤ 1 + (2 + b) * (⟪a, x⟫ / ‖x‖ ^ 2) := by
  have hp := he.trans_le ha
  constructor
  · have h := frequency_square x y a (⟪a, x⟫ / ‖x‖ ^ 2) (div_mul_cancel₀ _ he.ne').symm
    have h' : 2 * ⟪a, y⟫ - ⟪a, x⟫ / ‖x‖ ^ 2 * (2 * ⟪x, y⟫) ≤ b * ⟪a, x⟫ := by
      linarith only [h, hr, sq_nonneg ‖y + a‖]
    rw [← div_le_iff₀ hp] at h'
    refine le_trans (le_of_eq ?_) h'
    field_simp
  · have h := sq_nonneg ‖x + (y + a)‖
    rw [norm_add_sq_real, inner_add_right, real_inner_comm a x] at h
    rw [← neg_div, div_le_iff₀ he, add_mul, mul_assoc, div_mul_cancel₀ _ he.ne']
    linarith only [h, hr]

variable [CompleteSpace E] {X Y A : ℝ → E} {T : ℝ} {b : ℝ → ℝ} {s : Set ℝ}
local notation "τ" => volume.restrict (Ioo 0 T)

private lemma norm_energy (hT : 0 < T) (hc : ContinuousOn X (Icc 0 T)) (hy : MemLp Y 2 τ)
    (hx : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, X t - X s = ∫ r in s..t, Y r) :
    AbsolutelyContinuousOnInterval (fun t => ‖X t‖ ^ 2) 0 T ∧
      ∀ᵐ t ∂τ, HasDerivAt (fun r => ‖X r‖ ^ 2) (2 * ⟪X t, Y t⟫) t := by
  obtain ⟨M, hm⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hm' : MemLp X 2 τ := MemLp.of_bound
    ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ h => hm _ (Ioo_subset_Icc_self h))
  obtain ⟨a, ha, he⟩ := energy_identity hT hc hy hm' hx (s := univ)
    (ae_of_all _ fun _ => mem_univ _) (fun _ _ _ _ => real_inner_comm _ _)
  have he' : a =ᵐ[τ] fun t => ‖X t‖ ^ 2 := he.mono fun _ h =>
    h.1.trans (real_inner_self_eq_norm_sq _)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at he'
  have hca := ha.continuousOn
  rw [uIcc_of_le hT.le] at hca
  refine ⟨ha.congr ?_, (derivative_of_increments hT (hy.integrable (by norm_num)) hx).mono
    fun _ h => h.norm_sq⟩
  rw [uIcc_of_le hT.le]
  exact Measure.eqOn_Icc_of_ae_eq (μ := volume) hT.ne he' hca (hc.norm.pow 2)

private lemma extend_le {f g : ℝ → ℝ} (hT : 0 < T) (hf : AbsolutelyContinuousOnInterval f 0 T)
    (hg : AbsolutelyContinuousOnInterval g 0 T) (hle : ∀ᵐ t ∂τ, f t ≤ g t) :
    ∀ t ∈ Icc 0 T, f t ≤ g t := by
  have hc := hg.continuousOn.fun_sub hf.continuousOn
  rw [uIcc_of_le hT.le] at hc
  have he : (fun t => |g t - f t|) =ᵐ[τ] (fun t => g t - f t) :=
    hle.mono fun _ h => abs_of_nonneg (sub_nonneg.mpr h)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at he
  have eq := Measure.eqOn_Icc_of_ae_eq (μ := volume) hT.ne he hc.abs hc
  exact fun _ ht => sub_nonneg.mp (abs_eq_self.mp (eq ht))

/-- Let `X` be continuous on `[0,T]` in a real Hilbert space, `T > 0`, with increments
obtained by integrating a square-integrable path `Y`. Let `A` be square-integrable on
`(0,T)` and `⟪A t,X r⟫ = ⟪A r,X t⟫` on a full-measure set of times. Suppose almost
everywhere `‖X‖² ≤ ⟪A,X⟫` and `‖Y+A‖² ≤ b ⟪A,X⟫` for an integrable nonnegative `b`.
If `X T = 0`, then `X` vanishes throughout `[0,T]`. -/
public theorem backward_uniqueness (hT : 0 < T) (hc : ContinuousOn X (Icc 0 T))
    (hy : MemLp Y 2 τ) (ha : MemLp A 2 τ)
    (hx : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, X t - X s = ∫ r in s..t, Y r)
    (hs : ∀ᵐ t ∂τ, t ∈ s) (he : ∀ t ∈ s, ∀ r ∈ s, ⟪A t, X r⟫ = ⟪A r, X t⟫)
    (hb : IntegrableOn b (Ioo 0 T)) (hn : ∀ t, 0 ≤ b t)
    (hr : ∀ᵐ t ∂τ, ‖X t‖ ^ 2 ≤ ⟪A t, X t⟫ ∧ ‖Y t + A t‖ ^ 2 ≤ b t * ⟪A t, X t⟫)
    (hz : X T = 0) : ∀ t ∈ Icc 0 T, X t = 0 := by
  obtain ⟨a, hac, hda⟩ := energy_identity hT hc hy ha hx hs he
  obtain ⟨hec, hde⟩ := norm_energy hT hc hy hx
  have hle : ∀ᵐ t ∂τ, ‖X t‖ ^ 2 ≤ a t := (hr.and hda).mono fun _ h => h.1.1.trans_eq h.2.1.symm
  have hzero := frequency_zero hec hac (fun _ _ => sq_nonneg _) (extend_le hT hec hac hle)
    (by simp [hz]) hb hn
  suffices ∀ t ∈ Icc 0 T, ‖X t‖ ^ 2 = 0 by simpa using this
  apply hzero
  filter_upwards [hda, hde, hr] with r hd hd' hr' hp
  rw [hd.2.deriv, hd'.deriv, hd.1]
  exact log_bounds _ _ _ hp hr'.1 hr'.2

end MathlibExt.Analysis.SymmetricEnergy
