/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.InputToStateStability.Value
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smoothing a value function on a prescribed band

The kernel is nonnegative, has integral one and has sufficiently small support.
Average the finite-difference estimate and pass to the right derivative. This gives a
strict inequality wherever the smoothed value lies between two chosen levels.
A scalar cutoff is flat outside those levels.
-/

noncomputable section

open Set Filter Metric MeasureTheory WantedExt.Physics Topology
open scoped NNReal Interval ContDiff Convolution

namespace InputToStateStability

variable {n m : ℕ} {g : System n m} {A : ℝ → ℝ} {δ : ℝ}

section Average

variable (φ : ContDiffBump (0 : Space n))

private def avg (F : Space n → ℝ) : ℝ :=
  ∫ y, φ.normed Measure.addHaar y * F y ∂Measure.addHaar

private lemma avg_integrable {F : Space n → ℝ} (hF : Continuous F) :
    Integrable (fun y => φ.normed Measure.addHaar y * F y) Measure.addHaar :=
  (φ.continuous_normed.mul hF).integrable_of_hasCompactSupport
    (φ.hasCompactSupport_normed.mul_right (f' := F))

private lemma avg_const (a : ℝ) : avg φ (fun _ => a) = a := by
  unfold avg
  rw [integral_mul_const, φ.integral_normed, one_mul]

private lemma avg_affine {F : Space n → ℝ} (hF : Continuous F) (a b : ℝ) :
    avg φ (fun y => a * F y + b) = a * avg φ F + b := by
  have heq (y : Space n) :
      φ.normed Measure.addHaar y * (a * F y + b) =
        a * (φ.normed Measure.addHaar y * F y) + φ.normed Measure.addHaar y * b := by ring
  unfold avg
  simp_rw [heq]
  rw [integral_add ((avg_integrable φ hF).const_mul a) (avg_integrable φ continuous_const),
    integral_const_mul, integral_mul_const, φ.integral_normed, one_mul]

private lemma avg_mono {F G : Space n → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ y, ‖y‖ ≤ φ.rOut → F y ≤ G y) : avg φ F ≤ avg φ G := by
  apply integral_mono (avg_integrable φ hF) (avg_integrable φ hG)
  intro y
  by_cases hy : φ.normed Measure.addHaar y = 0
  · simp only [hy, zero_mul, le_refl]
  · have hmem : y ∈ Function.support (φ.normed Measure.addHaar) := hy
    rw [φ.support_normed_eq, mem_ball_zero_iff] at hmem
    exact mul_le_mul_of_nonneg_left (h _ hmem.le) (φ.nonneg_normed _)

private def smooth (F : Space n → ℝ) (x : Space n) : ℝ := avg φ fun y => F (x - y)

private lemma smooth_regular {F : Space n → ℝ} (hF : Continuous F) :
    ContDiff ℝ ∞ (smooth φ F) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    φ.contDiff_normed (hF.locallyIntegrable (μ := Measure.addHaar))

private lemma smooth_le {F : Space n → ℝ} (hF : Continuous F) {x : Space n} {a : ℝ}
    (h : ∀ y, ‖y‖ ≤ φ.rOut → F (x - y) ≤ a) : smooth φ F x ≤ a :=
  (avg_mono φ (hF.comp (continuous_const.sub continuous_id)) continuous_const h).trans_eq
    (avg_const φ a)

private lemma le_smooth {F : Space n → ℝ} (hF : Continuous F) {x : Space n} {a : ℝ}
    (h : ∀ y, ‖y‖ ≤ φ.rOut → a ≤ F (x - y)) : a ≤ smooth φ F x :=
  (avg_const φ a).symm.trans_le
    (avg_mono φ continuous_const (hF.comp (continuous_const.sub continuous_id)) h)

private lemma smooth_comparison {F : Space n → ℝ} (hF : Continuous F)
    {x v : Space n} {a b : ℝ}
    (h : ∀ y, dist y x ≤ φ.rOut → F (y + v) ≤ a * F y + b) :
    smooth φ F (x + v) ≤ a * smooth φ F x + b := by
  have hc : Continuous (fun y => F (x - y)) := hF.comp (continuous_const.sub continuous_id)
  unfold smooth
  rw [← avg_affine φ hc]
  apply avg_mono φ (hF.comp (continuous_const.sub continuous_id))
    ((continuous_const.mul hc).add continuous_const)
  intro y hy
  have hh : dist (x - y) x ≤ φ.rOut := by simpa [dist_eq_norm] using hy
  simpa only [sub_add_eq_add_sub] using! h _ hh

end Average

private lemma derivative_comparison {f h : ℝ → ℝ} {a b ρ : ℝ} (hρ : 0 < ρ)
    (hf : HasDerivAt f a 0) (hh : HasDerivAt h b 0) (h0 : f 0 = h 0)
    (hfh : ∀ t ∈ Icc 0 ρ, f t ≤ h t) : a ≤ b := by
  apply le_of_tendsto_of_tendsto hf.tendsto_slope_zero_right hh.tendsto_slope_zero_right
  filter_upwards [Ioc_mem_nhdsGT hρ] with t ht
  rw [zero_add, h0, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (by linarith only [hfh t (mem_Icc_of_Ioc ht)])
    (inv_nonneg.mpr ht.1.le)

private lemma directional_decay {G : Space n → ℝ} (hG : ContDiff ℝ ∞ G)
    {x v : Space n} {ρ ε : ℝ} (hρ : 0 < ρ)
    (h : ∀ t ∈ Icc 0 ρ, G (x + t • v) ≤ Real.exp (-t) * G x + ε * t) :
    fderiv ℝ G x v ≤ -G x + ε := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have hleft := (hG.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline (by simp)
  have hright : HasDerivAt (fun t : ℝ => Real.exp (-t) * G x + ε * t) (-G x + ε) 0 := by
    simpa using! ((((hasDerivAt_id' (0 : ℝ)).neg.exp).mul_const (G x)).add
      ((hasDerivAt_id' (0 : ℝ)).const_mul ε))
  exact derivative_comparison hρ hleft hright (by simp) h

/-- Choose a mollification which remains smooth at the origin, grows at infinity,
and has negative derivative on the entire transition interval. -/
public theorem Stable.smooth_band (h : Stable g A) (hδ : 0 < δ) (R : ℝ) :
    ∃ (G : Space n → ℝ) (b : ℝ), ContDiff ℝ ∞ G ∧ δ < b ∧ G 0 = 0 ∧
      (∀ x, ‖x‖ - 2 * δ ≤ G x) ∧ (∀ x, ‖x‖ ≤ R → G x < b) ∧
      ∀ x, δ < G x → G x < b → ∀ u, ‖u‖ ≤ 1 → fderiv ℝ G x (g (x, u)) < 0 := by
  have hF := h.value_continuous hδ
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : Space n) (R + 1)).image hF).bddAbove
  let b := max δ M + 1
  have hδb : δ < b := (le_max_left _ _).trans_lt (lt_add_one _)
  have hMb : M < b := (le_max_right _ _).trans_lt (lt_add_one _)
  have hb : 0 ≤ b + 2 * δ := by linarith only [hδ, hδb]
  obtain ⟨σ, hσ, hσ1, he⟩ := h.euler_estimate hδ hb hδ
  obtain ⟨η, hη, hnear⟩ := Metric.continuousWithinAt_iff.mp
    (h.comparison.1.1 0 self_mem_Ici) δ hδ
  let ρ := min σ (min δ (η / 2))
  have hρ : 0 < ρ := lt_min hσ (lt_min hδ (half_pos hη))
  have hρσ : ρ ≤ σ := min_le_left _ _
  have hρδ : ρ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hρη : ρ < η := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hη)
  let φ : ContDiffBump (0 : Space n) := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  let G := smooth φ (value g δ)
  have hG : ContDiff ℝ ∞ G := smooth_regular φ hF
  have hlow (x) : ‖x‖ - 2 * δ ≤ G x := by
    apply le_smooth φ hF
    intro y hy
    have hdiff := norm_sub_norm_le x (x - y)
    rw [sub_sub_cancel] at hdiff
    exact (show ‖x‖ - 2 * δ ≤ ‖x - y‖ - δ by
      linarith only [hdiff, show ‖y‖ ≤ ρ from hy, hρδ]).trans
      ((le_max_right _ _).trans (h.value_lower hδ _))
  refine ⟨G, b, hG, hδb, ?_, hlow, ?_, ?_⟩
  · apply le_antisymm
    · apply smooth_le φ hF
      intro y hy
      have hy' : ‖0 - y‖ < η := by simpa using (show ‖y‖ ≤ ρ from hy).trans_lt hρη
      have hn := hnear (norm_nonneg (0 - y))
        (by simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hy')
      rw [h.comparison.1.2.2.1, dist_zero_right, Real.norm_eq_abs] at hn
      exact (h.value_zero hδ ((le_abs_self _).trans hn.le)).le
    · exact le_smooth φ hF fun _ _ => (le_max_left _ _).trans (h.value_lower hδ _)
  · intro x hx
    apply lt_of_le_of_lt _ hMb
    apply smooth_le φ hF
    intro y hy
    have hdiff := (norm_sub_le x y).trans (add_le_add hx ((show ‖y‖ ≤ ρ from hy).trans
      (hρσ.trans hσ1)))
    exact hM (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hdiff))
  · intro x hx hxb u hu
    have hnorm : ‖x‖ ≤ b + 2 * δ := by linarith only [hlow x, hxb]
    apply lt_of_le_of_lt (directional_decay (x := x) (v := g (x,u)) (ε := δ) hG hσ ?_)
    · linarith only [hx]
    · intro t ht
      apply smooth_comparison φ hF
      intro y hy
      exact he x u y hnorm hu ((show dist y x ≤ ρ from hy).trans hρσ) t ht

/-! ## A decreasing scalar cutoff -/

/-- Integrate a smooth bump which is positive exactly on the transition interval. -/
public theorem smooth_cut {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ H : ℝ → ℝ, ContDiff ℝ ∞ H ∧ (∀ y, 0 ≤ H y ∧ H y ≤ H 0) ∧
      (∀ y < b, 0 < H y) ∧ (∀ y ≥ b, H y = 0) ∧ (∀ y > a, H y < H 0) ∧
      (∀ y, y ∈ Ioo a b → deriv H y < 0) ∧ (∀ y, y ∉ Ioo a b → deriv H y = 0) := by
  let c := (a + b) / 2
  let r := (b - a) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr hab)
  let φ : ContDiffBump c := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hiff (z : ℝ) : z ∈ ball c φ.rOut ↔ z ∈ Ioo a b := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    change -r < z - c ∧ z - c < r ↔ a < z ∧ z < b
    unfold r c
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hz (z : ℝ) (h : z ∉ Ioo a b) : φ z = 0 :=
    φ.zero_of_le_dist (le_of_not_gt (fun hlt => h ((hiff z).mp hlt)))
  have hp (z : ℝ) (h : z ∈ Ioo a b) : 0 < φ z :=
    φ.pos_of_mem_ball ((hiff z).mpr h)
  let H := fun x => ∫ t in x..b, φ t
  have hi (x y : ℝ) := φ.continuous.intervalIntegrable (μ := volume) x y
  have hder (y : ℝ) : HasDerivAt H (-φ y) y :=
    intervalIntegral.integral_hasDerivAt_left (hi y b)
      φ.continuous.stronglyMeasurable.stronglyMeasurableAtFilter φ.continuous.continuousAt
  have heq : deriv H = fun y => -φ y := funext fun y => (hder y).deriv
  have hc : ContDiff ℝ ∞ H :=
    contDiff_infty_iff_deriv.mpr ⟨fun y => (hder y).differentiableAt, heq.symm ▸ φ.contDiff.neg⟩
  have hsub (x y : ℝ) : H x - H y = ∫ t in x..y, φ t := by
    unfold H
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi x y) (hi y b), add_sub_cancel_right]
  have hzero (y : ℝ) (hy : b ≤ y) : H y = 0 := by
    unfold H
    rw [intervalIntegral.integral_symm]
    have h : EqOn (⇑φ) (fun _ => (0 : ℝ)) (Ioo b y) :=
      fun z h => hz z (fun h' => h.1.not_ge h'.2.le)
    rw [intervalIntegral.integral_congr_Ioo_of_le hy h]
    simp
  have hpos (y : ℝ) (hy : y < b) : 0 < H y := by
    let u := (max y a + b) / 2
    have hlt : max y a < b := max_lt hy hab
    have hmu : max y a < u := by unfold u; linarith only [hlt]
    have hub : u < b := by unfold u; linarith only [hlt]
    exact intervalIntegral.integral_pos hy φ.continuous.continuousOn
      (fun _ _ => φ.nonneg)
      ⟨u, ⟨(le_max_left _ _).trans hmu.le, hub.le⟩,
        hp u ⟨(le_max_right _ _).trans_lt hmu, hub⟩⟩
  refine ⟨H, hc, ?_, hpos, hzero, ?_, ?_, ?_⟩
  · intro y
    constructor
    · rcases le_or_gt b y with hy | hy
      · exact (hzero y hy).ge
      · exact (hpos y hy).le
    · rcases le_total 0 y with hy | hy
      · exact sub_nonneg.mp ((hsub 0 y).symm ▸
          intervalIntegral.integral_nonneg_of_forall hy φ.nonneg')
      · have h : EqOn (⇑φ) (fun _ => (0 : ℝ)) (Ioo y 0) :=
          fun z h => hz z (fun h' => h.2.not_ge (ha.trans h'.1).le)
        have h' := hsub y 0
        rw [intervalIntegral.integral_congr_Ioo_of_le hy h] at h'
        simpa using h'.le
  · intro y hy
    let u := (a + min y b) / 2
    have hlt : a < min y b := lt_min hy hab
    have hau : a < u := by unfold u; linarith only [hlt]
    have hum : u < min y b := by unfold u; linarith only [hlt]
    rw [← sub_pos, hsub]
    exact intervalIntegral.integral_pos (ha.trans hy) φ.continuous.continuousOn
      (fun _ _ => φ.nonneg)
      ⟨u, ⟨(ha.trans hau).le, hum.le.trans (min_le_left _ _)⟩,
        hp u ⟨hau, hum.trans_le (min_le_right _ _)⟩⟩
  · intro y hy
    rw [(hder y).deriv]
    exact neg_neg_of_pos (hp y hy)
  · intro y hy
    rw [(hder y).deriv, hz _ hy, neg_zero]

end InputToStateStability
