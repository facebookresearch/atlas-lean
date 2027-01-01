/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauFactors
public import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauLogBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.AbsMax

/-!
# Counting and removing nearby zeros

On the outer circle each removed factor has grown by at least a factor of three from the
center. The maximum principle applied to the quotient controls both the number of removed
factors and the logarithmic derivative of the remaining zero-free function.
-/

open Complex Metric

namespace MetaMathlibExt

private lemma prod_dist_growth {c w : ℂ} {R : ℝ} {S : Finset ℂ} (m : ℂ → ℕ)
    (hS : ∀ z ∈ S, z ∈ closedBall c R) (hw : w ∈ sphere c (4 * R)) :
    ‖∏ z ∈ S, (c - z) ^ m z‖ * 3 ^ (∑ z ∈ S, m z) ≤ ‖∏ z ∈ S, (w - z) ^ m z‖ := by
  rw [norm_prod, norm_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun z hz ↦ ?_
  rw [norm_pow, norm_pow, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← dist_eq_norm, ← dist_eq_norm]
  have hd := mem_closedBall.mp (hS z hz)
  rw [mem_sphere] at hw
  linarith [dist_triangle_right w c z, dist_comm c z]

/-- Suppose `f` is analytic on a neighborhood of a closed disk of radius `4R` about `c`,
nonzero at `c` and bounded by `‖f c‖ exp M` there. For `M, R > 0`, its zeros in the closed
disk of radius `R`, enumerated by `S`, have total multiplicity at most `M/log 3`. Subtracting
their pole terms from the logarithmic derivative leaves a remainder bounded by `8M/R` on the
closed disk of radius `R/4` away from the zeros. -/
public theorem zero_count_and_norm_logDeriv_sub_le {f : ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 < M) (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R)))
    (hc : f c ≠ 0) (hb : ∀ z ∈ closedBall c (4 * R), ‖f z‖ ≤ ‖f c‖ * Real.exp M)
    {S : Finset ℂ} (hS : ∀ z, z ∈ S ↔ z ∈ closedBall c R ∧ f z = 0) :
    (∑ z ∈ S, (analyticOrderNatAt f z : ℝ)) ≤ M / Real.log 3 ∧
      ∀ z ∈ closedBall c (R / 4), f z ≠ 0 →
        ‖logDeriv f z - ∑ a ∈ S, (analyticOrderNatAt f a : ℂ) / (z - a)‖ ≤ 8 * M / R := by
  have hR' : 0 < 4 * R := by positivity
  have hsub : closedBall c R ⊆ closedBall c (4 * R) := closedBall_subset_closedBall (by linarith)
  have hcenter : c ∈ closedBall c (4 * R) := mem_closedBall_self hR'.le
  have hS' (a : ℂ) (ha : a ∈ S) : a ∈ closedBall c (4 * R) ∧ f a = 0 ∧
      analyticOrderAt f a ≠ ⊤ := by
    obtain ⟨hd, he⟩ := (hS a).mp ha
    refine ⟨hsub hd, he, fun h ↦ hc ?_⟩
    exact (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_closedBall _ _).isPreconnected (hsub hd) (analyticOrderAt_eq_top.mp h)) hcenter
  obtain ⟨g, hg, hn, he, hl⟩ := exists_analytic_factor_of_finset hf S hS'
  let N := ∑ a ∈ S, analyticOrderNatAt f a
  let P (z : ℂ) := ‖∏ a ∈ S, (z - a) ^ analyticOrderNatAt f a‖
  have hp (z : ℂ) (hz : z ∈ closedBall c (4 * R)) : ‖f z‖ = P z * ‖g z‖ := by
    rw [he z hz, norm_mul]
  have hpc := hp c hcenter
  have hpos : 0 < P c * ‖g c‖ := hpc ▸ norm_pos_iff.mpr hc
  have hpc' : 0 < P c := pos_of_mul_pos_left hpos (norm_nonneg _)
  have hgc : 0 < ‖g c‖ := pos_of_mul_pos_right hpos hpc'.le
  have hbound (w : ℂ) (hw : w ∈ frontier (ball c (4 * R))) :
      ‖g w‖ ≤ ‖g c‖ * Real.exp M / 3 ^ N := by
    rw [frontier_ball _ hR'.ne'] at hw
    have hw' := sphere_subset_closedBall hw
    apply (le_div_iff₀ (by positivity : 0 < (3 : ℝ) ^ N)).mpr
    apply le_of_mul_le_mul_left _ hpc'
    have hprod : P c * 3 ^ N ≤ P w := prod_dist_growth (analyticOrderNatAt f)
      (fun z hz ↦ ((hS z).mp hz).1) hw
    rw [mul_comm ‖g w‖, ← mul_assoc, ← mul_assoc, ← hpc]
    exact (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)).trans
      (by rw [← hp w hw']; exact hb w hw')
  have hmax (z : ℂ) (hz : z ∈ closedBall c (4 * R)) :
      ‖g z‖ ≤ ‖g c‖ * Real.exp M / 3 ^ N := by
    apply norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hg.differentiableOn.diffContOnCl_ball (Set.Subset.refl _)) hbound
    rwa [closure_ball _ hR'.ne']
  constructor
  · have hN : (3 : ℝ) ^ N ≤ Real.exp M := le_of_mul_le_mul_left
      ((le_div_iff₀ (by positivity : 0 < (3 : ℝ) ^ N)).mp (hmax c hcenter)) hgc
    have h := Real.log_le_log (by positivity) hN
    rw [Real.log_exp, Real.log_pow] at h
    apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3))).mpr
    simpa [N] using h
  · intro z hz hne
    have hbig := hsub (closedBall_subset_closedBall (by linarith : R / 4 ≤ R) hz)
    rw [hl z hbig hne, add_sub_cancel_left]
    apply norm_logDeriv_le_of_ne_zero_on_ball hR hM (hg.mono (ball_subset_closedBall.trans hsub))
      _ _ hz
    · intro w hw hgw
      apply hn w ((hS w).mpr ⟨ball_subset_closedBall hw, ?_⟩) hgw
      rw [he w (hsub (ball_subset_closedBall hw)), hgw, mul_zero]
    · intro w hw
      exact (hmax w (hsub (ball_subset_closedBall hw))).trans
        (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))

end MetaMathlibExt
