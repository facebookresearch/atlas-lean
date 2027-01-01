/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.GumbelPlanning
import Mathlib.Algebra.BigOperators.Fin

/-! # Tests for `CSLibExt.Algorithms.Lean.MDP.GumbelPlanning` -/

namespace CSLibExtTest.Algorithms.Lean.MDP.GumbelPlanning

open MeasureTheory ProbabilityTheory Finset Real Cslib.Algorithms.Lean.MarkovDecision.GumbelPlanning

-- Test section: two actions with equal logits, values `0` and `1` and `φ = id`. Planning over
-- one sampled action has mean value `1 / 2`, and over both `e / (1 + e)`.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Fin 2 → Ω → ℝ} (hG : ∀ a, Measurable (G a)) (hind : iIndepFun G P)
    (hcdf : ∀ a x, cdf (P.map (G a)) x = gumbelCDF 0 1 x) (B : ℕ → Ω → Fin 2)
    (hBm : ∀ k, AEMeasurable (B k) P)
    (hB : ∀ᵐ ω ∂P, ∀ k, 1 ≤ k → B k ω ∈ topSet (fun a => 0 + G a ω) k ∧
      ∀ a ∈ topSet (fun a => 0 + G a ω) k,
        0 + G a ω + id (![0, 1] a) ≤ 0 + G (B k ω) ω + id (![0, 1] (B k ω))) :
    ∫ ω, (![0, 1] : Fin 2 → ℝ) (B 1 ω) ∂P = 1 / 2 ∧
      ∫ ω, (![0, 1] : Fin 2 → ℝ) (B 2 ω) ∂P = exp 1 / (1 + exp 1) := by
  obtain ⟨-, -, -, h1, h2, -⟩ := gumbelPlanning hG hind hcdf (fun _ => 0) ![0, 1] monotone_id B
    hBm hB
  refine ⟨?_, ?_⟩
  · rw [h1]
    norm_num [Fin.sum_univ_two]
  · rw [show (2 : ℕ) = Fintype.card (Fin 2) from rfl, h2]
    norm_num [Fin.sum_univ_two]

/-! ### A deterministic instance with three actions -/

private def s3 : Fin 3 → ℝ := ![3, 2, 1]

private def q3 : Fin 3 → ℝ := ![0, 2, 4]

-- With scores `3, 2, 1`, the action of index `i` has exactly `i` actions of larger score.
private theorem card_s3 (a : Fin 3) : (univ.filter fun c => s3 a < s3 c).card = a.val := by
  have h : (univ.filter fun c => s3 a < s3 c) = univ.filter fun c : Fin 3 => c.val < a.val := by
    ext c
    simp only [mem_filter, mem_univ, true_and]
    fin_cases a <;> fin_cases c <;> norm_num [s3]
  rw [h]
  fin_cases a <;> rfl

private theorem mem_topSet_s3 (a : Fin 3) (k : ℕ) : a ∈ topSet s3 k ↔ a.val < k := by
  simp only [topSet, Set.mem_ofPred_eq, card_s3]

-- The action of index `min k 3 - 1`, chosen when `k` actions are kept.
private def b3 (k : ℕ) : Fin 3 := ⟨min k 3 - 1, by omega⟩

private theorem b3_spec (k : ℕ) (hk : 1 ≤ k) :
    b3 k ∈ topSet s3 k ∧ ∀ a ∈ topSet s3 k, s3 a + id (q3 a) ≤ s3 (b3 k) + id (q3 (b3 k)) := by
  obtain rfl | rfl | h : k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
  · refine ⟨by rw [mem_topSet_s3]; norm_num [b3], fun a ha => ?_⟩
    rw [mem_topSet_s3] at ha
    fin_cases a <;> simp_all [b3, s3, q3]
  · refine ⟨by rw [mem_topSet_s3]; norm_num [b3], fun a ha => ?_⟩
    rw [mem_topSet_s3] at ha
    fin_cases a <;> simp_all [b3, s3, q3]; norm_num
  · have e : b3 k = 2 := Fin.ext (by simp [b3, min_eq_right h])
    refine ⟨by rw [mem_topSet_s3, e]; exact h, fun a _ => ?_⟩
    rw [e]
    fin_cases a <;> norm_num [s3, q3]

-- Test section: keeping `1`, `2` and `3` actions, the planner chooses the actions of index
-- `0`, `1` and `2`, whose values `0 < 2 < 4` increase strictly; the theorem orders the values.
example : (∀ k k', 1 ≤ k → k ≤ k' → q3 (b3 k) ≤ q3 (b3 k')) ∧
    q3 (b3 1) = 0 ∧ q3 (b3 2) = 2 ∧ q3 (b3 3) = 4 := by
  refine ⟨fun k k' hk hkk' => value_le_of_topSet monotone_id ?_ b3 b3_spec hk hkk', ?_, ?_, ?_⟩
  · intro a c h
    fin_cases a <;> fin_cases c <;> first | rfl | (norm_num [s3, q3] at h)
  all_goals norm_num [b3, q3]

end CSLibExtTest.Algorithms.Lean.MDP.GumbelPlanning
