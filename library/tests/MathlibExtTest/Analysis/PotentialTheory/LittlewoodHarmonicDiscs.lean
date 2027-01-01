/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PotentialTheory.LittlewoodHarmonicDiscs
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog

/-!
# Harmonic functions that vanish on many small discs: tests

The disc of radius `1 / 4` about `0` is an admissible family, and the function
`log (max (4 ‖z‖) 1) / log 4` solves its Dirichlet problem, so the hypotheses of the main theorem
are consistent. Two equal discs are not an admissible family.
-/

namespace MathlibExtTest.Analysis.PotentialTheory.LittlewoodHarmonicDiscs

open MathlibExt.Analysis.AMR22Problem7040Wanted Real

/-- The disc of radius `1 / 4` about the origin is an admissible family. -/
example : IsAdmissibleCenters 1 (1 / 4) fun _ => 0 := by
  refine ⟨fun _ w hw => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  have h : ‖w - 0‖ ≤ 1 / 4 := hw
  rw [sub_zero] at h
  linarith

/-- Two discs with the same centre are not disjoint. -/
example (r : ℝ) (hr : 0 ≤ r) : ¬ IsAdmissibleCenters 2 r fun _ => 0 := fun h =>
  have h0 : (0 : ℂ) ∈ closedDisc 0 r := by simpa [closedDisc] using hr
  Set.disjoint_left.1 (h.2 0 1 (by decide)) h0 h0

/-- The solution of the Dirichlet problem for the disc of radius `1 / 4` about the origin. -/
private noncomputable def annulusSolution (z : ℂ) : ℝ := log (max (4 * ‖z‖) 1) / log 4

example : IsDirichletData annulusSolution 1 (1 / 4) fun _ => 0 := by
  have hcont : Continuous annulusSolution := by
    refine (Continuous.log (by fun_prop) fun z => ?_).div_const _
    exact (lt_max_of_lt_right one_pos).ne'
  have hlog : log 4 ≠ 0 := (log_pos (by norm_num)).ne'
  have houter (w : ℂ) (hw : 1 / 4 < ‖w‖) : annulusSolution w = 1 + log ‖w‖ / log 4 := by
    rw [annulusSolution, max_eq_left (by linarith), log_mul (by norm_num) (by linarith), add_div,
      div_self hlog]
  refine ⟨⟨hcont.continuousOn, fun z hz ρ hρ hsub => ?_⟩, fun z hz => ?_, fun _ w hw => ?_,
    hcont.continuousOn⟩
  · have hΩ (w : ℂ) (hw : w ∈ Omega 1 (1 / 4) fun _ => 0) : 1 / 4 < ‖w‖ := by
      by_contra! h
      exact hw.2 (Set.mem_iUnion.2 ⟨0, by simpa [closedDisc] using h⟩)
    have hz0 : ρ < ‖z‖ := by
      by_contra! h
      have := hΩ 0 (hsub (by simpa [closedDisc] using h))
      norm_num at this
    have h1 : circleAverage annulusSolution z ρ = annulusSolution z := by
      calc circleAverage annulusSolution z ρ
          = circleAverage (fun w => 1 + (log 4)⁻¹ • log ‖w - 0‖) z ρ := by
            refine circleAverage_congr_sphere fun w hw => ?_
            rw [abs_of_pos hρ, Metric.mem_sphere, dist_eq_norm] at hw
            rw [houter w (hΩ w (hsub hw.le)), sub_zero, smul_eq_mul, div_eq_inv_mul]
        _ = 1 + log ‖z‖ / log 4 := by
            have h2 : ContinuousOn (fun w : ℂ => ‖w - 0‖) (Metric.sphere z ρ) := by fun_prop
            have h3 : CircleIntegrable (fun w : ℂ => (log 4)⁻¹ • log ‖w - 0‖) z ρ := by
              refine ((continuousOn_const (c := (log 4)⁻¹)).smul
                (h2.log fun w hw h => ?_)).circleIntegrable hρ.le
              rw [norm_eq_zero, sub_zero] at h
              rw [h, Metric.mem_sphere, dist_zero_left] at hw
              linarith
            rw [circleAverage_fun_add (circleIntegrable_const _ _ _) h3,
              circleAverage_const, circleAverage_fun_smul,
              circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hρ.ne', sub_zero,
              posLog_eq_log, log_mul (inv_ne_zero hρ.ne') (by linarith), log_inv,
              add_neg_cancel_left, smul_eq_mul, div_eq_inv_mul]
            rw [abs_of_nonneg (by positivity), inv_mul_eq_div, one_le_div hρ]
            exact hz0.le
        _ = annulusSolution z := (houter z (hΩ z hz)).symm
    rw [← h1, circleAverage_def, smul_eq_mul, one_div]
    simp only [circleMap, mul_comm Complex.I]
  · rw [annulusSolution, hz, mul_one, max_eq_left (by norm_num), div_self hlog]
  · have h : ‖w‖ ≤ 1 / 4 := by simpa [closedDisc] using hw
    rw [annulusSolution, max_eq_right (by linarith), log_one, zero_div]

/-- A weaker form with the bound `r ^ 2`. -/
example : ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ → ∀ N : ℕ, (⌊1 / r⌋₊ : ℝ) ^ (2 - δ) ≤ N →
    ∀ (c : Fin N → ℂ) (h : ℂ → ℝ), IsAdmissibleCenters N r c → IsDirichletData h N r c →
      ∃ j : Fin N, ∫ θ : ℝ in (0 : ℝ)..(2 * π),
        h (c j + (↑(2 * r) : ℂ) * Complex.exp (Complex.I * (↑θ : ℂ))) ≤ r ^ 2 := by
  obtain ⟨δ, hδ, H⟩ := conjecture_holds
  refine ⟨min δ 1, lt_min hδ one_pos, fun r hr hrδ N hN c h hc hh => ?_⟩
  have hr1 : r ≤ 1 := hrδ.trans (min_le_right _ _)
  have h1 : (1 : ℝ) ≤ ⌊1 / r⌋₊ := by
    exact_mod_cast Nat.le_floor (by simpa using (one_le_div hr).2 hr1)
  obtain ⟨j, hj⟩ := H r hr (hrδ.trans (min_le_left _ _)) N
    ((rpow_le_rpow_of_exponent_le h1 (by linarith [min_le_left δ 1])).trans hN) c hc h hh
  refine ⟨j, hj.trans ?_⟩
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_ge hr hr1 (by push_cast; linarith)

end MathlibExtTest.Analysis.PotentialTheory.LittlewoodHarmonicDiscs
