/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.DiskEnergyCover
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A cover adapted to a logarithm

For a holomorphic function on the unit disk, maximize its real part with a logarithmic
depth penalty along a radial segment. Use the derivative threshold at a nonzero
maximizer to select covering disks. A bound on the derivative times the boundary
depth controls the variation of the real part on each smaller disk.
-/

public section

open Set Metric Real MeasureTheory
namespace Complex

private lemma radial_max {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    {L : ℝ} (hL : 0 < L) {z : ℂ} (hz : ‖z‖ < 1) (hl : -Real.log (1 - ‖z‖) ≤ L) :
    ∃ a : ℂ, ‖a‖ ≤ ‖z‖ ∧ ‖z - a‖ ≤ 1 - ‖a‖ ∧ (g z).re ≤ (g a).re + 1 ∧
      (a = 0 ∨ 1 ≤ L * (1 - ‖a‖) * ‖deriv g a‖) := by
  let φ (t : ℝ) := (t : ℂ) * z
  let U (t : ℝ) := (g (φ t)).re + Real.log (1 - t * ‖z‖) / L
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖φ t‖ = t * ‖z‖ := by
    rw [show φ t = (t : ℂ) * z from rfl, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  have hle (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := mul_le_of_le_one_left (norm_nonneg z) ht.2
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := sub_pos.mpr ((hle t ht).trans_lt hz)
  have hm : MapsTo φ (Icc 0 1) (ball 0 1) := fun t ht => mem_ball_zero_iff.mpr
    ((he t ht).trans_lt ((hle t ht).trans_lt hz))
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt U ((deriv g (φ t) * z).re + (-‖z‖ / (1 - t * ‖z‖)) / L) t := by
    have ht' : HasDerivAt φ z t := by simpa [φ] using (hasDerivAt_id' t).ofReal_comp.mul_const z
    have hc := reCLM.hasFDerivAt.comp_hasDerivAt t
      ((hg.hasDerivAt (isOpen_ball.mem_nhds (hm ht))).comp t ht')
    have hs := ((((hasDerivAt_id' t).mul_const ‖z‖).const_sub 1).log (hpos t ht).ne').div_const L
    rw [one_mul] at hs
    exact hc.add hs
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (show ContinuousOn U (Icc 0 1) from fun t h => (hd t h).continuousAt.continuousWithinAt)
  refine ⟨φ t, (he t ht).trans_le (hle t ht), ?_, ?_, ?_⟩
  · unfold φ
    rw [← one_sub_mul, norm_mul, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2), norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    linarith
  · have h : U 1 ≤ U t := hmax (right_mem_Icc.mpr zero_le_one)
    simp only [U, φ, ofReal_one, one_mul] at h
    have h1 := div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos (hpos t ht).le (sub_le_self _ (mul_nonneg ht.1 (norm_nonneg z)))) hL.le
    dsimp [φ]
    have hb : -Real.log (1 - ‖z‖) / L ≤ 1 := (div_le_one hL).mpr hl
    rw [neg_div] at hb
    linarith
  · by_cases h : φ t = 0
    · exact Or.inl h
    right
    have ht0 : 0 < t := ht.1.lt_of_ne (fun e => h (by simp [φ, ← e]))
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr fun e => h (by simp [φ, e])
    have hs := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos (hd t ht).hasFDerivAt.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_openSegment_subset
        ((convex_Icc (0 : ℝ) 1).openSegment_subset ht (left_mem_Icc.mpr zero_le_one)))
    rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, zero_sub, neg_mul, neg_nonpos] at hs
    have h' := nonneg_of_mul_nonneg_right hs ht0
    have hb := re_le_norm (deriv g (φ t) * z)
    rw [norm_mul] at hb
    rw [he t ht]
    have hd' := hpos t ht
    have hh : ‖z‖ / (1 - t * ‖z‖) / L ≤ (deriv g (φ t) * z).re := by
      rw [neg_div, neg_div] at h'
      linarith
    rw [div_le_iff₀ hL, div_le_iff₀ hd'] at hh
    apply le_of_mul_le_mul_right _ hz0
    linarith only [hh, mul_le_mul_of_nonneg_left hb (mul_pos hL hd').le]

private lemma nearby_log_bound {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    {D : ℝ} (hD : 0 < D) (hd : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ D / (1 - ‖z‖))
    {a y : ℂ} (ha : ‖a‖ < 1) (hy : ‖y - a‖ ≤ (1 - ‖a‖) / 2) : (g y).re ≤ (g a).re + D := by
  let r := (1 - ‖a‖) / 2
  have hr : 0 < r := by unfold r; linarith
  have hle (z : ℂ) (hz : z ∈ closedBall a r) : r ≤ 1 - ‖z‖ := by
    rw [mem_closedBall, dist_eq_norm] at hz
    unfold r at *
    linarith [norm_sub_norm_le z a]
  have hs : closedBall a r ⊆ ball (0 : ℂ) 1 := fun z hz =>
    mem_ball_zero_iff.mpr (sub_pos.mp (hr.trans_le (hle z hz)))
  have h := (convex_closedBall a r).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => hg.differentiableAt (isOpen_ball.mem_nhds (hs hz)))
    (fun z hz => (hd z (hs hz)).trans (div_le_div_of_nonneg_left hD.le hr (hle z hz)))
    (mem_closedBall_self hr.le) (by simpa [mem_closedBall, dist_eq_norm] using hy :
      y ∈ closedBall a r)
  have ht := (re_le_norm _).trans (h.trans (mul_le_mul_of_nonneg_left hy (div_pos hD hr).le))
  change (g y - g a).re ≤ D / r * r at ht
  rw [sub_re, div_mul_cancel₀ _ hr.ne'] at ht
  linarith

/-- Let `g` be holomorphic on the open unit disk with `‖g'(z)‖ ≤ D / (1 - ‖z‖)`
there for `D > 0`. Assume `1/2 ≤ R < 1`, `L > 0`, and `−log(1 - R) ≤ L`.
There is a finite set of anchors `a` with `‖a‖ ≤ R²` such that for every `‖z‖ ≤ R²`
some anchor satisfies `‖z - a‖ ≤ 4 (1 - ‖a‖)` and `Re g(z) ≤ Re g(a) + D + 1`.
Their number is at most one plus `64 L² / π` times the integral of `‖g'‖²` on the
closed disk of radius `R` about zero. -/
theorem exists_log_derivative_cover {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    {D R L : ℝ} (hD : 0 < D) (hd : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ D / (1 - ‖z‖))
    (hr : 1 / 2 ≤ R) (hr1 : R < 1) (hL : 0 < L) (hl : -Real.log (1 - R) ≤ L) :
    ∃ s : Finset ℂ, (s.card : ℝ) ≤ 64 * L ^ 2 *
        ((∫ z in closedBall (0 : ℂ) R, ‖deriv g z‖ ^ 2) / π) + 1 ∧
      (∀ a ∈ s, ‖a‖ ≤ R ^ 2) ∧ ∀ z : ℂ, ‖z‖ ≤ R ^ 2 →
        ∃ a ∈ s, ‖z - a‖ ≤ 4 * (1 - ‖a‖) ∧ (g z).re ≤ (g a).re + (D + 1) := by
  classical
  obtain ⟨s, hcard, hs, hcover⟩ := exists_disk_energy_cover (hg.deriv isOpen_ball) hr hr1 hL
  refine ⟨insert 0 s, ?_, ?_, ?_⟩
  · have hi : ((insert 0 s).card : ℝ) ≤ s.card + 1 := by
      exact_mod_cast Finset.card_insert_le 0 s
    exact hi.trans (by linarith)
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl|h
    · simp [sq_nonneg]
    · exact hs _ h
  intro z hz
  have hzr : ‖z‖ ≤ R := hz.trans (by nlinarith)
  have hlog := (neg_le_neg (Real.log_le_log (sub_pos.mpr hr1) (sub_le_sub_left hzr 1))).trans hl
  obtain ⟨y, hy, hzy, hv, h⟩ := radial_max hg hL (hzr.trans_lt hr1) hlog
  rcases h with rfl|ht
  · refine ⟨0, Finset.mem_insert_self _ _, ?_, by linarith⟩
    rw [norm_zero] at hzy ⊢
    linarith
  obtain ⟨a, ha, hya⟩ := hcover y (hy.trans hz) ht
  have ha1 : ‖a‖ < 1 := (hs a ha).trans_lt (by nlinarith)
  refine ⟨a, Finset.mem_insert_of_mem ha, ?_, ?_⟩
  · linarith [norm_sub_le_norm_sub_add_norm_sub z y a, norm_sub_norm_le a y, norm_sub_rev a y]
  · linarith [nearby_log_bound hg hD hd ha1 hya]

end Complex
