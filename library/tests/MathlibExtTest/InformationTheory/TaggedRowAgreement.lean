/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TaggedRowAgreement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open InformationTheory.TaggedRowAgreement ProbabilityTheory Finset

private lemma two_tail (a b : ℝ) : poissonBinomialTail ![a, b] 1 = a + b - a * b := by
  have h := poissonBinomialTail_eq_add ![a, b] 0
  have hz : poissonBinomialTail ![a, b] 0 = 1 := by
    rw [poissonBinomialTail, ← Nat.range_succ_eq_Icc_zero, sum_poissonBinomialPMF]
  rw [hz] at h; simp [poissonBinomialPMF, Fin.prod_univ_two] at h; linarith

-- Same tagged size and mean. At α=2/5, one hit suffices, but the unequal sections
-- (two accepted symbols, zero) give 2/3, strictly above the singleton-section tail 5/9.
example : threshold 2 (2 / 5) = 1 ∧
    poissonBinomialTail ![(2 / 3 : ℝ), 0] 1 = 2 / 3 ∧
    poissonBinomialTail ![(1 / 3 : ℝ), 1 / 3] 1 = 5 / 9 ∧ (5 / 9 : ℝ) < 2 / 3 := by
  norm_num [threshold, two_tail]

-- Thus the supremum at target size D need not equal the graph-of-a-word tail: at radius
-- 3/5 the usual ternary Hamming ball of length two contains only 5 of the 9 words.
example : (5 / 9 : ℝ) < worst 2 3 2 1 := by
  let v : Fin 2 → Fin 4 := ![2, 0]
  have h := profile_le (q := 3) (h := 1) (t := 2) v (by decide)
  have he : (fun i ↦ (v i).val / (3 : ℝ)) = ![2 / 3, 0] := by
    funext i; fin_cases i <;> norm_num [v]
  change poissonBinomialTail (fun i ↦ (v i).val / (3 : ℝ)) 1 ≤ _ at h
  rw [he, two_tail] at h; linarith

-- One two-row table avoids a shared full-hit witness for every two-element tagged target.
-- This is nonvacuous: two identical rows could both be accepted by their common graph.
example : ∃ G : Fin 2 → Fin 2 → Fin 16, ∀ T : Finset (Fin 2 × Fin 16), T.card = 2 →
    (univ.filter fun x ↦ 2 ≤ (univ.filter fun i ↦ (i, G x i) ∈ T).card).card < 2 := by
  obtain ⟨G, hg⟩ := unified 2 2 16
  refine ⟨G, fun T ht ↦ ?_⟩
  have hh := (hg T 1 (by constructor <;> norm_num)).2 (card_pos.mp (by omega)) 2 (by decide)
  rw [show threshold 2 1 = 2 by simp [threshold], ht] at hh; apply hh
  have hu := full_bound 2 16 2
  have hz := (attained 2 16 2 2)
  obtain ⟨S, _, hs⟩ := hz
  rw [full_profile] at hs
  have hn : 0 ≤ worst 2 16 2 2 := hs ▸ prod_nonneg (by intros; positivity)
  have h₂ := pow_le_pow_left₀ hn hu 2
  norm_num [cost, Nat.choose] at h₂ ⊢; linarith
