/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.BellmanClosedStatistics
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Tests for Bellman-closed statistics

* The mean and the second moment together are Bellman closed for every discount.
* The second moment alone is not, for the discount `1/2`: the span of `1` and `z²` holds only even
  functions, and `(1 + z/2)²` is not even.
* The exponential statistic `E[exp Z]` is not, for the discount `1/2`: by the second item, `exp`
  would be a polynomial of degree at most one.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.BellmanClosedStatistics

open Polynomial Cslib.Algorithms.Lean.MarkovDecision

/-- The first two moments. -/
noncomputable def moments : Fin 2 → ℝ → ℝ := ![fun z ↦ z, fun z ↦ z ^ 2]

/-- The first two moments are Bellman closed for every discount. -/
theorem moments_closed (γ : ℝ) : IsBellmanClosed γ moments := by
  refine (isBellmanClosed_iff γ moments).1.2 fun r i ↦ ?_
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈
      Submodule.span ℝ (insert (fun _ : ℝ ↦ (1 : ℝ)) (Set.range moments)) :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hz : (fun z : ℝ ↦ z) ∈
      Submodule.span ℝ (insert (fun _ : ℝ ↦ (1 : ℝ)) (Set.range moments)) :=
    Submodule.subset_span (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
  have hz2 : (fun z : ℝ ↦ z ^ 2) ∈
      Submodule.span ℝ (insert (fun _ : ℝ ↦ (1 : ℝ)) (Set.range moments)) :=
    Submodule.subset_span (Set.mem_insert_of_mem _ ⟨1, rfl⟩)
  fin_cases i
  · have e : (fun z ↦ moments 0 (r + γ * z)) = r • (fun _ : ℝ ↦ (1 : ℝ)) + γ • fun z ↦ z := by
      funext z
      simp [moments]
    simp only [Fin.zero_eta, e]
    exact add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ hz)
  · have e : (fun z ↦ moments 1 (r + γ * z)) =
        r ^ 2 • (fun _ : ℝ ↦ (1 : ℝ)) + (2 * r * γ) • (fun z ↦ z) + γ ^ 2 • fun z ↦ z ^ 2 := by
      funext z
      simp [moments]
      ring
    simp only [Fin.mk_one, e]
    exact add_mem (add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ hz))
      (Submodule.smul_mem _ _ hz2)

/-- The second moment alone is not Bellman closed for the discount `1/2`. -/
theorem square_not_closed : ¬ IsBellmanClosed (1 / 2) ![fun z : ℝ ↦ z ^ 2] := by
  intro hc
  have hmem := (isBellmanClosed_iff (1 / 2) ![fun z : ℝ ↦ z ^ 2]).1.1 hc 1 0
  let K : Submodule ℝ (ℝ → ℝ) :=
    LinearMap.ker (LinearMap.id - LinearMap.funLeft ℝ ℝ fun x : ℝ ↦ -x)
  have hle : Submodule.span ℝ (insert (fun _ : ℝ ↦ (1 : ℝ)) (Set.range ![fun z : ℝ ↦ z ^ 2])) ≤
      K := by
    rw [Submodule.span_le]
    rintro f (rfl | ⟨j, rfl⟩)
    · ext x
      simp
    · fin_cases j
      ext x
      simp
  have h0 := LinearMap.mem_ker.1 (hle hmem)
  rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h0
  have h := congrFun h0 2
  norm_num [LinearMap.funLeft_apply] at h

/-- The exponential statistic is not Bellman closed for the discount `1/2`. -/
theorem exp_not_closed : ¬ IsBellmanClosed (1 / 2) ![Real.exp] := by
  intro hc
  have hW := ((isBellmanClosed_iff (1 / 2) ![Real.exp]).2
    (fun i ↦ by fin_cases i; exact Real.continuous_exp) (by norm_num)
    (by rw [abs_of_pos (by norm_num)]; norm_num)).1 hc
  obtain ⟨p, hp, hpf⟩ :=
    (hW Real.exp).1 (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨0, rfl⟩))
  have hset : insert (fun _ : ℝ ↦ (1 : ℝ)) (Set.range ![Real.exp]) =
      Set.range ![fun _ : ℝ ↦ (1 : ℝ), Real.exp] := by
    rw [Matrix.range_cons (fun _ : ℝ ↦ (1 : ℝ)), Set.insert_eq]
  have hfin : Module.finrank ℝ
      (Submodule.span ℝ (insert (fun _ : ℝ ↦ (1 : ℝ)) (Set.range ![Real.exp]))) ≤ 2 := by
    rw [hset]
    exact (finrank_range_le_card (R := ℝ) ![fun _ : ℝ ↦ (1 : ℝ), Real.exp]).trans (by simp)
  have hp0 : p ≠ 0 := by
    rintro rfl
    simpa using congrFun hpf 0
  have hdeg : p.natDegree ≤ 1 := by
    have := (natDegree_lt_iff_degree_lt hp0).2 (hp.trans_le (by exact_mod_cast hfin))
    omega
  have hp' := eq_X_add_C_of_natDegree_le_one hdeg
  have e0 := congrFun hpf 0
  have e1 := congrFun hpf 1
  have e2 := congrFun hpf 2
  rw [hp'] at e0 e1 e2
  simp only [eval_add, eval_mul, eval_C, eval_X, Real.exp_zero] at e0 e1 e2
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hb : p.coeff 1 ^ 2 = 0 := by nlinarith
  have he : Real.exp 1 = 1 := by nlinarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hb]
  have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
  linarith

end CSLibExtTest.Algorithms.Lean.MDP.BellmanClosedStatistics
