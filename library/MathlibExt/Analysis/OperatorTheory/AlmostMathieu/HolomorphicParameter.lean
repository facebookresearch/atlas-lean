/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

/-!
# Holomorphic functions depending on a real parameter

Let `F : ℝ → ℂ → ℂ` be continuous on `ℝ × U` with `U` open and holomorphic in the second
variable. The complex derivative of `F` is again continuous on `ℝ × U`, and integrals of `F` over
bounded intervals of the parameter are holomorphic on `U`.
-/

@[expose] public section

open Filter Topology Complex Set MeasureTheory Metric

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

variable {F : ℝ → ℂ → ℂ} {U : Set ℂ}

/- Uniform continuity in the parameter over compact sets of the holomorphic variable. -/
private theorem eventually_forall_norm_sub_lt (hU : IsOpen U)
    (hF : ContinuousOn (fun p : ℝ × ℂ ↦ F p.1 p.2) (univ ×ˢ U)) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ U) (x₀ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in 𝓝 x₀, ∀ z ∈ K, ‖F x z - F x₀ z‖ < η := by
  have h1 : ∀ z ∈ K, ∀ᶠ p : ℝ × ℂ in 𝓝 (x₀, z), ‖F p.1 p.2 - F x₀ p.2‖ < η := by
    intro z hz
    have hz' : ((x₀, z) : ℝ × ℂ) ∈ (univ : Set ℝ) ×ˢ U := ⟨mem_univ _, hKU hz⟩
    have hopen : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
    have hc1 : ContinuousAt (fun p : ℝ × ℂ ↦ F p.1 p.2) (x₀, z) :=
      hF.continuousAt (hopen.mem_nhds hz')
    have hc2 : ContinuousAt (fun p : ℝ × ℂ ↦ F x₀ p.2) (x₀, z) := by
      have h3 : ContinuousAt (fun p : ℝ × ℂ ↦ ((x₀, p.2) : ℝ × ℂ)) (x₀, z) := by fun_prop
      exact ContinuousAt.comp (f := fun p : ℝ × ℂ ↦ ((x₀, p.2) : ℝ × ℂ))
        (g := fun p : ℝ × ℂ ↦ F p.1 p.2) hc1 h3
    have h4 : Tendsto (fun p : ℝ × ℂ ↦ ‖F p.1 p.2 - F x₀ p.2‖) (𝓝 (x₀, z)) (𝓝 0) := by
      have := (hc1.sub hc2).norm
      simpa [ContinuousAt] using this
    exact h4.eventually (gt_mem_nhds hη)
  exact hK.eventually_forall_of_forall_eventually h1

/-- Let `U` be an open subset of `ℂ` and let `F : ℝ → ℂ → ℂ` be jointly continuous on `ℝ × U` and
holomorphic on `U` in the second variable. Then the complex derivative of `F` in the second variable
is jointly continuous on `ℝ × U`. -/
theorem continuousOn_deriv_param (hU : IsOpen U)
    (hF : ContinuousOn (fun p : ℝ × ℂ ↦ F p.1 p.2) (univ ×ˢ U))
    (hd : ∀ x, DifferentiableOn ℂ (F x) U) :
    ContinuousOn (fun p : ℝ × ℂ ↦ deriv (F p.1) p.2) (univ ×ˢ U) := by
  rintro ⟨x₀, z₀⟩ ⟨-, hz₀⟩
  apply ContinuousAt.continuousWithinAt
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz₀)
  rw [Metric.continuousAt_iff']
  intro η hη
  have h1 := eventually_forall_norm_sub_lt hU hF (isCompact_closedBall z₀ R) hRU x₀
    (show 0 < η * R / 8 by positivity)
  have hd0 : ContinuousAt (deriv (F x₀)) z₀ :=
    ((hd x₀).deriv hU).continuousOn.continuousAt (hU.mem_nhds hz₀)
  have h2 : ∀ᶠ z in 𝓝 z₀, dist (deriv (F x₀) z) (deriv (F x₀) z₀) < η / 2 :=
    Metric.continuousAt_iff'.mp hd0 (η / 2) (by positivity)
  have h3 : ∀ᶠ z in 𝓝 z₀, z ∈ ball z₀ (R / 2) := ball_mem_nhds z₀ (by positivity)
  rw [nhds_prod_eq]
  filter_upwards [h1.prod_mk (h2.and h3)] with p hp
  obtain ⟨hp1, hp2, hp3⟩ := hp
  have hsub : ∀ z ∈ closedBall p.2 (R / 2), z ∈ closedBall z₀ R := by
    intro z hz
    rw [mem_closedBall] at hz ⊢
    rw [mem_ball] at hp3
    calc dist z z₀ ≤ dist z p.2 + dist p.2 z₀ := dist_triangle _ _ _
      _ ≤ R / 2 + R / 2 := add_le_add hz hp3.le
      _ = R := by ring
  have hpU : p.2 ∈ U := hRU (hsub _ (mem_closedBall_self (by positivity)))
  have hdiff : DifferentiableOn ℂ (fun z ↦ F p.1 z - F x₀ z) U := (hd p.1).sub (hd x₀)
  have h4 : ‖deriv (fun z ↦ F p.1 z - F x₀ z) p.2‖ ≤ (η * R / 8) / (R / 2) := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by positivity)]
      exact hdiff.mono fun z hz ↦ hRU (hsub z hz)
    · intro z hz
      exact (hp1 z (hsub z (sphere_subset_closedBall hz))).le
  have h5 : deriv (fun z ↦ F p.1 z - F x₀ z) p.2 = deriv (F p.1) p.2 - deriv (F x₀) p.2 :=
    deriv_fun_sub ((hd p.1).differentiableAt (hU.mem_nhds hpU))
      ((hd x₀).differentiableAt (hU.mem_nhds hpU))
  rw [h5] at h4
  calc dist (deriv (F p.1) p.2) (deriv (F x₀) z₀)
      ≤ dist (deriv (F p.1) p.2) (deriv (F x₀) p.2) +
        dist (deriv (F x₀) p.2) (deriv (F x₀) z₀) := dist_triangle _ _ _
    _ < (η * R / 8) / (R / 2) + η / 2 := by
        rw [dist_eq_norm]
        exact add_lt_add_of_le_of_lt h4 hp2
    _ ≤ η := by
        have : (η * R / 8) / (R / 2) = η / 4 := by field_simp; ring
        rw [this]
        linarith

/-- Let `U` be an open subset of `ℂ` and let `F : ℝ → ℂ → ℂ` be jointly continuous on `ℝ × U` and
holomorphic on `U` in the second variable. For all real `a, b` the function `z ↦ ∫ x in a..b, F x z`
has a complex derivative at every point `z₀` of `U`, which is the integral over `x` from `a` to `b`
of the derivative of `F x` at `z₀`. -/
theorem hasDerivAt_intervalIntegral_param (hU : IsOpen U)
    (hF : ContinuousOn (fun p : ℝ × ℂ ↦ F p.1 p.2) (univ ×ˢ U))
    (hd : ∀ x, DifferentiableOn ℂ (F x) U) (a b : ℝ) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    HasDerivAt (fun z ↦ ∫ x in a..b, F x z) (∫ x in a..b, deriv (F x) z₀) z₀ := by
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz₀)
  have hF' := continuousOn_deriv_param hU hF hd
  have hcont : ∀ {H : ℝ → ℂ → ℂ}, ContinuousOn (fun p : ℝ × ℂ ↦ H p.1 p.2) (univ ×ˢ U) →
      ∀ z ∈ U, Continuous fun x ↦ H x z := by
    intro H hH z hz
    exact hH.comp_continuous (by fun_prop : Continuous fun x : ℝ ↦ ((x, z) : ℝ × ℂ))
      (fun x ↦ ⟨mem_univ _, hz⟩)
  have hK : IsCompact ((uIcc a b) ×ˢ closedBall z₀ R) :=
    isCompact_uIcc.prod (isCompact_closedBall z₀ R)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hF'.mono (prod_mono (subset_univ _) hRU))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun z x ↦ deriv (F x) z) (bound := fun _ ↦ C) (s := ball z₀ R)
    (ball_mem_nhds z₀ hR) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hU.mem_nhds hz₀] with z hz
    exact (hcont hF z hz).aestronglyMeasurable
  · exact (hcont hF z₀ hz₀).intervalIntegrable _ _
  · exact (hcont hF' z₀ hz₀).aestronglyMeasurable
  · refine Eventually.of_forall fun x hx z hz ↦ ?_
    exact hC (x, z) ⟨uIoc_subset_uIcc hx, ball_subset_closedBall hz⟩
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun x _ z hz ↦ ?_
    exact ((hd x).differentiableAt
      (hU.mem_nhds (hRU (ball_subset_closedBall hz)))).hasDerivAt

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu
