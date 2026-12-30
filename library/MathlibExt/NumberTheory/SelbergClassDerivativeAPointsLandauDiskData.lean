/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauDiskGrowth
public import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauDisks

/-!
# Local estimates for the Landau contour

The same disk estimates will be used on the horizontal edge, in changing the upper endpoint,
and on every strip in the descent of the left edge.
-/

open Complex Filter Metric

namespace MetaMathlibExt

/-- The disk estimates for `f` about the points `B+it`, for `t ≥ T` and `1 ≤ D ≤ t/100`.
All the zeros within `8D` are in the open strip `(E₂,E₁)` and have total multiplicity at
most `C D log t`. After subtracting their poles the logarithmic derivative has norm at most
`C log t` on the disk of radius `2D` away from the zeros. -/
@[expose] public def HasLandauDiskBounds (f : ℂ → ℂ) (B E₂ E₁ T C : ℝ) : Prop :=
  ∀ t D : ℝ, T ≤ t → 1 ≤ D → 100 * D ≤ t → ∃ S : Finset ℂ,
    (∀ w, w ∈ S ↔ w ∈ closedBall (B + t * I : ℂ) (8 * D) ∧ f w = 0) ∧
    (∀ w ∈ S, E₂ < w.re ∧ w.re < E₁) ∧
    (∑ w ∈ S, (analyticOrderNatAt f w : ℝ)) ≤ C * D * Real.log t ∧
    ∀ z ∈ closedBall (B + t * I : ℂ) (2 * D), f z ≠ 0 →
      ‖logDeriv f z - ∑ w ∈ S, (analyticOrderNatAt f w : ℂ) / (z - w)‖ ≤ C * Real.log t

/-- Suppose the `k`-th derivative of `F` omits `a` to the right of `E₁` and to the left of
`E₂` at absolute heights at least `τ`, including the two boundary lines in the respective
regions. If its distance from `a` is bounded below by `δ > 0` on the line of real part `B`,
then the moving disk estimates hold at all sufficiently large heights. -/
public theorem SelbergClassFunction.hasLandauDiskBounds (F : SelbergClassFunction)
    (k : ℕ) (a : ℂ) {B E₂ E₁ τ δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ t : ℝ, δ ≤ ‖iteratedDeriv k F.toFun (B + t * I) - a‖)
    (h₁ : ∀ s : ℂ, E₁ ≤ s.re → iteratedDeriv k F.toFun s ≠ a)
    (h₂ : ∀ s : ℂ, s.re ≤ E₂ → τ ≤ |s.im| → iteratedDeriv k F.toFun s ≠ a) :
    ∃ T C : ℝ, 0 < C ∧ HasLandauDiskBounds (fun z ↦ iteratedDeriv k F.toFun z - a) B E₂ E₁ T C := by
  let f (z : ℂ) := iteratedDeriv k F.toFun z - a
  obtain ⟨K, hK, hg⟩ := F.exists_norm_iteratedDeriv_sub_le_on_disk k a B hδ
  obtain ⟨T, hT⟩ := eventually_atTop.mp hg
  let C := max K (K / Real.log 3)
  have hCK : K ≤ C := le_max_left _ _
  refine ⟨max T (2 * τ), C, hK.trans_le hCK, ?_⟩
  intro t D ht hD hDt
  obtain ⟨ht', htτ⟩ := max_le_iff.mp ht
  have hd : 0 < D := by linarith
  have hl : 0 < Real.log t := Real.log_pos (by linarith)
  let c : ℂ := B + t * I
  let R := 8 * D
  have hR : 0 < R := by unfold R; positivity
  have hR' : 4 * R = 32 * D := by unfold R; ring
  have hi (z : ℂ) (hz : z ∈ closedBall c (4 * R)) : 0 < z.im ∧ τ ≤ z.im := by
    rw [mem_closedBall, dist_eq_norm, hR'] at hz
    have h := (abs_im_le_norm _).trans hz
    simp only [sub_im, c, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add, abs_le] at h
    constructor <;> linarith
  have ha : AnalyticOnNhd ℂ f (closedBall c (4 * R)) := by
    intro z hz
    have hne : z ≠ 1 := fun e ↦ by simpa [e] using (hi z hz).1
    exact (F.analyticAt_iteratedDeriv k hne).fun_sub analyticAt_const
  have hfin := F.finite_aPoints_of_isCompact k a h₁ (isCompact_closedBall c R)
  let S := hfin.toFinset
  have hs (w : ℂ) : w ∈ S ↔ w ∈ closedBall c R ∧ f w = 0 := by simp [S, f, sub_eq_zero]
  have hc : 0 < ‖f c‖ := hδ.trans_le (hb t)
  have hbound (z : ℂ) (hz : z ∈ closedBall c (4 * R)) :
      ‖f z‖ ≤ ‖f c‖ * Real.exp (K * D * Real.log t) :=
    (hT t ht' D hD hDt z (hR' ▸ hz)).trans (mul_le_mul_of_nonneg_right (hb t) (by positivity))
  obtain ⟨hn, he⟩ := zero_count_and_norm_logDeriv_sub_le hR (by positivity)
    ha (norm_pos_iff.mp hc) hbound hs
  refine ⟨S, hs, ?_, hn.trans ?_, ?_⟩
  · intro w hw
    obtain ⟨hmem, heq⟩ := (hs w).mp hw
    have hw' : iteratedDeriv k F.toFun w = a := sub_eq_zero.mp heq
    have ht' := (hi w (closedBall_subset_closedBall (by linarith : R ≤ 4 * R) hmem)).2
    exact ⟨lt_of_not_ge fun h ↦ h₂ w h (ht'.trans (le_abs_self _)) hw',
      lt_of_not_ge fun h ↦ h₁ w h hw'⟩
  · rw [show K * D * Real.log t / Real.log 3 = K / Real.log 3 * D * Real.log t by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le) hl.le
  · intro z hz hne
    apply (he z (by rwa [show R / 4 = 2 * D by unfold R; ring]) hne).trans
    rw [show 8 * (K * D * Real.log t) / R = K * Real.log t by unfold R; field_simp]
    exact mul_le_mul_of_nonneg_right hCK hl.le

end MetaMathlibExt
