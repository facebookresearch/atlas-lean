/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Basic
public import Mathlib.Analysis.Meromorphic.IsolatedZeros
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Topology

import Mathlib.Tactic.Linarith

/-!
# Jensen's formula with a movable centre

For a meromorphic function `g` on the complex plane, Jensen's formula with arbitrary centre
expresses `log ‖g c‖`, for almost every `c`, by its mean over a circle about `c` and a sum over the
zeros and poles of `g` near `c`.
-/

@[expose] public section

open MeasureTheory Metric Real Set Filter Topology MeromorphicOn

namespace ValueDistribution

-- The integrals of `‖z - u‖⁻¹` over a disc are bounded uniformly in `u`.
theorem exists_forall_setIntegral_inv_norm_sub_le (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ u : ℂ,
    IntegrableOn (fun z : ℂ ↦ ‖z - u‖⁻¹) (closedBall 0 R) ∧
      ∫ z in closedBall (0 : ℂ) R, ‖z - u‖⁻¹ ≤ C := by
  have hloc : LocallyIntegrable (fun z : ℂ ↦ ‖z‖⁻¹) := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
      (by norm_num [Complex.finrank_real_complex]) (by norm_num [Complex.finrank_real_complex]) ?_
      (by fun_prop)
    filter_upwards with z
    simp [Real.rpow_neg_one, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z))]
  set I := ∫ z in closedBall (0 : ℂ) (2 * R + 1), ‖z‖⁻¹ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun z ↦ by positivity
  have hV0 : 0 ≤ volume.real (closedBall (0 : ℂ) R) := measureReal_nonneg
  refine ⟨I + volume.real (closedBall (0 : ℂ) R), by positivity, fun u ↦ ?_⟩
  by_cases hu : ‖u‖ ≤ R + 1
  · -- translate
    have hi : IntegrableOn (fun z : ℂ ↦ ‖z‖⁻¹) (closedBall 0 (2 * R + 1)) :=
      hloc.integrableOn_isCompact (isCompact_closedBall _ _)
    have hT : MeasurePreserving (fun z : ℂ ↦ z - u) := measurePreserving_sub_right volume u
    have hTe : MeasurableEmbedding (fun z : ℂ ↦ z - u) := measurableEmbedding_subRight u
    have hi' := (hT.integrableOn_comp_preimage hTe).2 hi
    have hsub : closedBall (0 : ℂ) R ⊆ (fun z : ℂ ↦ z - u) ⁻¹' closedBall 0 (2 * R + 1) := by
      intro z hz
      simp only [mem_preimage, mem_closedBall_zero_iff] at hz ⊢
      exact (norm_sub_le z u).trans (by linarith)
    refine ⟨hi'.mono_set hsub, ?_⟩
    have h1 : ∫ z in (fun z : ℂ ↦ z - u) ⁻¹' closedBall 0 (2 * R + 1), ‖z - u‖⁻¹ = I :=
      hT.setIntegral_preimage_emb hTe (fun z ↦ ‖z‖⁻¹) _
    have h2 := setIntegral_mono_set hi' (Eventually.of_forall fun z ↦ by
      simp only [Function.comp_apply, Pi.zero_apply]; positivity) (Eventually.of_forall hsub)
    simp only [Function.comp_apply] at h2
    linarith
  · -- the integrand is at most `1`
    have hb : ∀ z ∈ closedBall (0 : ℂ) R, ‖(‖z - u‖⁻¹)‖ ≤ 1 := by
      intro z hz
      rw [mem_closedBall_zero_iff] at hz
      have h1 : 1 ≤ ‖z - u‖ := by
        have := norm_sub_norm_le u z
        rw [norm_sub_rev] at this
        linarith [not_le.1 hu]
      rw [norm_inv, norm_norm]
      exact inv_le_one_of_one_le₀ h1
    have hfin : volume (closedBall (0 : ℂ) R) ≠ ⊤ := measure_closedBall_lt_top.ne
    refine ⟨Measure.integrableOn_of_bounded hfin (by fun_prop)
      ((ae_restrict_mem measurableSet_closedBall).mono hb), ?_⟩
    have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (measure_closedBall_lt_top (x := (0 : ℂ)) (r := R)) hb
    rw [one_mul] at h2
    linarith [le_abs_self (∫ z in closedBall (0 : ℂ) R, ‖z - u‖⁻¹), Real.norm_eq_abs
      (∫ z in closedBall (0 : ℂ) R, ‖z - u‖⁻¹)]

/-- The support in a closed disc about the origin of a function with locally finite support. -/
noncomputable def suppBall (D : Function.locallyFinsupp ℂ ℤ) (R : ℝ) : Finset ℂ :=
  ((D.toClosedBall R).finiteSupport (isCompact_closedBall 0 |R|)).toFinset

theorem mem_suppBall {D : Function.locallyFinsupp ℂ ℤ} {R : ℝ} (hR : 0 ≤ R) {u : ℂ} :
    u ∈ suppBall D R ↔ ‖u‖ ≤ R ∧ D u ≠ 0 := by
  rw [suppBall, Set.Finite.mem_toFinset, Function.mem_support]
  by_cases hu : u ∈ closedBall (0 : ℂ) |R|
  · rw [Function.locallyFinsuppWithin.toClosedBall_eval_within _ hu]
    rw [mem_closedBall_zero_iff, abs_of_nonneg hR] at hu
    simp [hu]
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
    rw [mem_closedBall_zero_iff, abs_of_nonneg hR] at hu
    simp [hu]

/-- **Jensen's formula** at almost every centre. Let `g` be meromorphic on `ℂ` and vanish
identically near no point, with divisor `D`. For almost every `c` and all `r > 0`, `log ‖g c‖` is
the average of `log ‖g‖` over the circle of radius `r` about `c` minus the sum of
`D u * log⁺ (r / ‖c - u‖)` over the zeros and poles `u` of `g` in any disc about `0` that contains
the disc of radius `r` about `c`. -/
theorem ae_log_norm_eq_circleAverage_sub {g : ℂ → ℂ} (hg : Meromorphic g)
    (hord : ∀ z, meromorphicOrderAt g z ≠ ⊤) :
    ∀ᵐ c : ℂ, ∀ r R : ℝ, 0 < r → ‖c‖ + r ≤ R →
      Real.log ‖g c‖ = circleAverage (fun z ↦ Real.log ‖g z‖) c r -
        ∑ u ∈ suppBall (divisor g univ) R, (divisor g univ u : ℝ) * log⁺ (r * ‖c - u‖⁻¹) := by
  have hg' : MeromorphicOn g univ := hg.meromorphicOn
  have h1 : ∀ᵐ c : ℂ, AnalyticAt ℂ g c ∧ g c ≠ 0 := by
    have h2 : ∀ᶠ c in codiscreteWithin (univ : Set ℂ), AnalyticAt ℂ g c ∧ g c ≠ 0 := by
      filter_upwards [hg'.analyticAt_mem_codiscreteWithin,
        hg'.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦ hord z] with c h3 h4
      exact ⟨h3, h4⟩
    have h3 := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℂ)) MeasurableSet.univ h2
    rwa [Measure.restrict_univ] at h3
  filter_upwards [h1] with c hc r R hr hR
  have hR0 : 0 ≤ R := (add_nonneg (norm_nonneg c) hr.le).trans hR
  have hord0 : meromorphicOrderAt g c = 0 := by
    rw [hc.1.meromorphicOrderAt_eq, hc.1.analyticOrderAt_eq_zero.2 hc.2]
    rfl
  have hcr : closedBall c |r| ⊆ univ := subset_univ _
  have hJ := MeromorphicOn.circleAverage_log_norm hr.ne' (hg'.mono_set hcr) (c := c)
  have hdc : divisor g (closedBall c |r|) c = 0 := by
    rw [divisor_apply (hg'.mono_set hcr) (mem_closedBall_self (abs_nonneg r)), hord0]
    rfl
  rw [hdc, hc.1.meromorphicTrailingCoeffAt_of_ne_zero hc.2] at hJ
  simp only [Int.cast_zero, zero_mul, add_zero] at hJ
  rw [hJ, abs_of_pos hr]
  have hdiv (u : ℂ) (hu : u ∈ closedBall c r) :
      divisor g (closedBall c r) u = divisor g univ u := by
    rw [divisor_apply (hg'.mono_set (subset_univ _)) hu, divisor_apply hg' (mem_univ u)]
  have hsum : ∑ᶠ u, (divisor g (closedBall c r) u : ℝ) * Real.log (r * ‖c - u‖⁻¹) =
      ∑ u ∈ suppBall (divisor g univ) R, (divisor g univ u : ℝ) * log⁺ (r * ‖c - u‖⁻¹) := by
    rw [finsum_eq_sum_of_support_subset (s := suppBall (divisor g univ) R)]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : u ∈ closedBall c r
      · rw [hdiv u hu]
        rcases eq_or_ne u c with rfl | huc
        · rw [abs_of_pos hr] at hdc
          rw [← hdiv u hu, hdc]
          simp
        · congr 1
          refine (Real.posLog_eq_log ?_).symm
          have h2 : 0 < ‖c - u‖ := norm_pos_iff.2 (sub_ne_zero.2 huc.symm)
          rw [abs_of_nonneg (by positivity), ← div_eq_mul_inv, one_le_div h2, ← dist_eq_norm]
          exact mem_closedBall'.1 hu
      · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu, Int.cast_zero, zero_mul]
        rw [mem_closedBall', not_le, dist_eq_norm] at hu
        have h2 : 0 < ‖c - u‖ := hr.trans hu
        rw [(Real.posLog_eq_zero_iff _).2, mul_zero]
        rw [abs_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_one h2]
        exact hu.le
    · intro u hu
      rw [Function.mem_support] at hu
      have h2 : divisor g (closedBall c r) u ≠ 0 := by
        intro h3
        exact hu (by rw [h3, Int.cast_zero, zero_mul])
      have h3 : u ∈ closedBall c r := by
        by_contra h4
        exact h2 (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ h4)
      rw [Finset.mem_coe, mem_suppBall hR0]
      refine ⟨?_, by rwa [← hdiv u h3]⟩
      have h4 := norm_le_norm_add_norm_sub' u c
      rw [mem_closedBall, dist_eq_norm] at h3
      linarith
  rw [hsum]
  ring

end ValueDistribution
