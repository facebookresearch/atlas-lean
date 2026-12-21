/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.Complex.ZeroDensity.UnimodularTaylor
import MathlibExt.Data.Set.DensityLiminf

/-!
# Tests for the zero-density dichotomy

The function `exp z - 1` has unimodular normalized Taylor coefficients at all positive
indices and vanishes at the origin, so the dichotomy gives its positive zero-density bound.
The shifted square checks the boundary of a closed disk and the multiplicity convention.
The zero function checks the need for positive coefficient lower density.
-/

open Filter
open scoped BigOperators Topology

open scoped Classical in
private theorem shiftedSquare_zeroCount (R : ℝ) :
    Complex.zeroCount (fun z : ℂ => (z - 1) ^ 2) R =
      if (1 : ℂ) ∈ Metric.closedBall 0 R then 2 else 0 := by
  classical
  rw [Complex.zeroCount_eq_finsum_analyticOrderNatAt (by fun_prop)]
  have horder (z : ℂ) :
      analyticOrderNatAt (fun w : ℂ => (w - 1) ^ 2) z =
        2 • analyticOrderNatAt (fun w : ℂ => w - 1) z :=
    analyticOrderNatAt_pow (f := fun w : ℂ => w - 1) (by fun_prop) 2
  rw [finsum_eq_sum_of_support_subset (s := {(1 : ℂ)})]
  · rw [Finset.sum_singleton, horder]
    by_cases h : (1 : ℂ) ∈ Metric.closedBall 0 R
    · simp [h, analyticOrderNatAt]
    · simp [h]
  · intro z hz
    by_contra h
    have hne : z ≠ (1 : ℂ) := by simpa using h
    exact hz (by
      dsimp only
      rw [horder, analyticOrderNatAt, analyticOrderAt_id_sub_const_of_ne hne]
      simp)

-- Just inside radius one there are no zeros. The double zero lies on the radius one boundary.
private theorem shiftedSquare_zeroCount_inside :
    Complex.zeroCount (fun z : ℂ => (z - 1) ^ 2) (1 / 2) = 0 := by
  rw [shiftedSquare_zeroCount]
  norm_num [Metric.mem_closedBall]

private theorem shiftedSquare_zeroCount_ge_two (R : ℝ) (hR : 1 ≤ R) :
    2 ≤ Complex.zeroCount (fun z : ℂ => (z - 1) ^ 2) R := by
  have hmono := Complex.zeroCount_mono (F := fun z : ℂ => (z - 1) ^ 2) (by fun_prop)
  have hboundary : Complex.zeroCount (fun z : ℂ => (z - 1) ^ 2) 1 = 2 := by
    rw [shiftedSquare_zeroCount]
    simp
  rw [← hboundary]
  exact hmono hR

private theorem shiftedSquare_zeroCount_nonneg (R : ℝ) :
    0 ≤ Complex.zeroCount (fun z : ℂ => (z - 1) ^ 2) R :=
  Complex.zeroCount_nonneg (by fun_prop) R

-- The missing index at zero is irrelevant when computing the lower density on [1, N].
private theorem exp_sub_one_positive_zeroDensity :
    ∃ χ : ℝ, 0 < χ ∧ (χ : EReal) ≤ liminf (fun R : ℝ =>
      ((Complex.zeroCount (fun z => Complex.exp z - 1) R / R : ℝ) : EReal)) atTop := by
  classical
  let ω : ℕ → ℂ := fun n => if n = 0 then 0 else 1
  have hden : Set.lowerDensity {n : ℕ | ‖ω n‖ = 1} = 1 := by
    rw [Set.lowerDensity_eq_liminf_Icc]
    apply Filter.Tendsto.liminf_eq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    rw [Finset.filter_true_of_mem (fun n hn => by
      have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
      simp [ω, hn0])]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    simp [hN0]
  have hs (z : ℂ) : HasSum (fun n : ℕ => ω n * z ^ n / (n.factorial : ℂ))
      (Complex.exp z - 1) := by
    have he : HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp z
    have hsingle : HasSum (fun n : ℕ => if n = 0 then (1 : ℂ) else 0) 1 :=
      hasSum_ite_eq 0 1
    convert he.sub hsingle using 1
    ext n
    by_cases hn : n = 0 <;> simp [ω, hn]
  have hg (δ : ℝ) (hδ : 0 < δ) :
      ∃ A : ℝ, ∀ z : ℂ, ‖Complex.exp z - 1‖ ≤ A * Real.exp ((1 + δ) * ‖z‖) := by
    refine ⟨2, fun z => ?_⟩
    have h : ‖z‖ ≤ (1 + δ) * ‖z‖ := by
      rw [add_mul, one_mul]
      exact le_add_of_nonneg_right (mul_nonneg hδ.le (norm_nonneg z))
    calc
      ‖Complex.exp z - 1‖ ≤ ‖Complex.exp z‖ + 1 := by simpa using norm_sub_le (Complex.exp z) 1
      _ ≤ Real.exp ((1 + δ) * ‖z‖) + Real.exp ((1 + δ) * ‖z‖) :=
        add_le_add ((Complex.norm_exp_le_exp_norm z).trans (Real.exp_le_exp.mpr h))
          (Real.one_le_exp_iff.mpr ((norm_nonneg z).trans h))
      _ = 2 * Real.exp ((1 + δ) * ‖z‖) := (two_mul _).symm
  obtain ⟨χ, hχ, h⟩ := Complex.le_liminf_zeroCount_div_or_eq_mul_exp 1 1 (by norm_num)
  refine ⟨χ, hχ, ?_⟩
  rcases h (fun z => Complex.exp z - 1) ω (by fun_prop) hs hg hden with hgap | ⟨Θ, α, _, hΘ, heq⟩
  · exact hgap
  · have hzero : Θ = 0 := by simpa using (heq 0).symm
    simp [hzero] at hΘ

-- At density zero the identically zero function meets the other hypotheses with type bound zero.
private theorem zeroFunction_violates_zeroDensity_dichotomy :
    Set.lowerDensity {n : ℕ | ‖(fun _ : ℕ => (0 : ℂ)) n‖ = 1} = 0 ∧
    Differentiable ℂ (fun _ : ℂ => (0 : ℂ)) ∧
    (∀ z : ℂ, HasSum (fun n : ℕ => 0 * z ^ n / (n.factorial : ℂ)) 0) ∧
    (∀ δ : ℝ, 0 < δ → ∃ A : ℝ, ∀ z : ℂ, ‖(0 : ℂ)‖ ≤ A * Real.exp ((0 + δ) * ‖z‖)) ∧
    ∀ χ : ℝ, 0 < χ → ¬ ((χ : EReal) ≤ liminf (fun R : ℝ =>
      ((Complex.zeroCount (fun _ : ℂ => 0) R / R : ℝ) : EReal)) atTop ∨
      ∃ Θ α : ℂ, ‖α‖ = 1 ∧ ‖Θ‖ = 1 ∧ ∀ z : ℂ, 0 = Θ * Complex.exp (α * z)) := by
  refine ⟨?_, differentiable_const _, ?_, fun δ _ => ⟨0, fun z => by simp⟩, ?_⟩
  · rw [Set.lowerDensity_eq_liminf_Icc]
    simp
  · intro z
    simp
  intro χ hχ
  rintro (h | ⟨Θ, α, _, hΘ, heq⟩)
  · simp only [Complex.zeroCount_const, zero_div, EReal.coe_zero, Filter.liminf_const] at h
    exact (not_le_of_gt (show (0 : EReal) < (χ : EReal) by exact_mod_cast hχ)) h
  · have hzero : Θ = 0 := by simpa using (heq 0).symm
    simp [hzero] at hΘ

-- The boundary count at radius one is exactly two: zero inside a smaller disk, two with
-- multiplicity on the closed boundary.
private theorem shiftedSquare_zeroCount_at_one :
    Complex.zeroCount (fun z : ℂ => (z - 1) ^ 2) 1 = 2 := by
  rw [shiftedSquare_zeroCount]
  norm_num [Metric.mem_closedBall]
