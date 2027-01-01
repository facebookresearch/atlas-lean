/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.WeightedJudges

/-!
# Tests for weighing judges of different quality

* Three judges with `p = (9/10, 6/10, 6/10)`: the majority errs with probability `26/125`; the
  weighted vote follows the first judge and errs with probability `1/10`.
* One judge with `p = 3/4`: the weighted vote follows it and errs with probability `1/4`.
* A judge with `p = 1/2` has weight `0`.
* Ties: two judges with `p = 3/4` disagree with score `0`; the rule that says `true` at ties and
  the rule that says `false` at ties have the same error.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.WeightedJudges

open Finset Cslib.MachineLearning.VerifiableRewards

-- A sum over vote vectors of `n + 1` judges, split by the vote of the first judge.
private theorem sum_succ {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ v, f v = ∑ b : Bool, ∑ v : Fin n → Bool, f (Fin.cons b v) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) ↦ Bool).sum_comp, Fintype.sum_prod_type]
  rfl

-- The three judges.
private noncomputable def p3 : Fin 3 → ℝ := ![9 / 10, 6 / 10, 6 / 10]

-- The three judges are right with probability strictly between `0` and `1`.
private theorem p3_mem (k : Fin 3) : p3 k ∈ Set.Ioo (0 : ℝ) 1 := by
  fin_cases k <;> simp [p3] <;> norm_num

-- The third coordinate of a vote vector built from three votes.
private theorem cons_two (a b c : Bool) (f : Fin 0 → Bool) :
    (Fin.cons a (Fin.cons b (Fin.cons c f : Fin 1 → Bool) : Fin 2 → Bool) : Fin 3 → Bool) 2 =
      c := rfl

-- The majority of three votes.
private def maj (v : Fin 3 → Bool) : Bool := (v 0 && v 1) || (v 0 && v 2) || (v 1 && v 2)

/-- Three judges with `p = (9/10, 6/10, 6/10)`: the majority errs with probability `26/125`. -/
example : (judgesModel p3 fun k ↦ Set.Ioo_subset_Icc_self (p3_mem k)).risk maj = 26 / 125 := by
  simp only [Cslib.MachineLearning.NaiveBayes.Params.risk, Fintype.sum_bool]
  simp only [sum_succ, Fintype.sum_bool, Fintype.sum_unique]
  simp [Cslib.MachineLearning.NaiveBayes.Params.joint, judgesModel, maj, p3, Fin.prod_univ_succ,
    cons_two]
  norm_num

/-- Three judges with `p = (9/10, 6/10, 6/10)`: the weighted vote follows the first judge and
errs with probability `1/10`, whatever it says at ties. -/
example (h : (Fin 3 → Bool) → Bool)
    (hpos : ∀ v, 0 < ∑ k, Real.log (p3 k / (1 - p3 k)) * (if v k then 1 else -1) → h v = true)
    (hneg : ∀ v, ∑ k, Real.log (p3 k / (1 - p3 k)) * (if v k then 1 else -1) < 0 →
      h v = false) :
    (∀ v, h v = v 0) ∧
      (judgesModel p3 fun k ↦ Set.Ioo_subset_Icc_self (p3_mem k)).risk h = 1 / 10 := by
  have h0 : ∑ k : Fin 2, |Real.log (p3 k.succ / (1 - p3 k.succ))| <
      Real.log (p3 0 / (1 - p3 0)) := by
    have e1 : p3 0 / (1 - p3 0) = 9 := by norm_num [p3]
    have e2 : ∀ k : Fin 2, p3 k.succ / (1 - p3 k.succ) = 3 / 2 := fun k ↦ by
      fin_cases k <;> norm_num [p3]
    have hl : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    simp only [e2, e1, abs_of_pos hl, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have : (2 : ℝ) * Real.log (3 / 2) = Real.log (9 / 4) := by
      rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.log_pow]; norm_num
    push_cast
    rw [this]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  obtain ⟨h1, h2⟩ := weighted_vote_follows_one_judge p3 p3_mem h0 h hpos hneg
  refine ⟨h1, ?_⟩
  rw [h2]
  norm_num [p3]

/-- One judge with `p = 3/4`: the weighted vote follows it and errs with probability `1/4`. -/
example (h : (Fin 1 → Bool) → Bool)
    (hpos : ∀ v, 0 < ∑ k, Real.log (![3 / 4] k / (1 - ![3 / 4] k)) * (if v k then 1 else -1) →
      h v = true)
    (hneg : ∀ v, ∑ k, Real.log (![3 / 4] k / (1 - ![3 / 4] k)) * (if v k then 1 else -1) < 0 →
      h v = false) :
    (∀ v, h v = v 0) ∧ (judgesModel ![(3 / 4 : ℝ)] fun k ↦ by
      fin_cases k; simp; norm_num).risk h = 1 / 4 := by
  have hp : ∀ k, (![3 / 4] : Fin 1 → ℝ) k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ by
    fin_cases k; simp; norm_num
  have h0 : ∑ k : Fin 0, |Real.log ((![3 / 4] : Fin 1 → ℝ) k.succ /
      (1 - (![3 / 4] : Fin 1 → ℝ) k.succ))| <
      Real.log ((![3 / 4] : Fin 1 → ℝ) 0 / (1 - (![3 / 4] : Fin 1 → ℝ) 0)) := by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact Real.log_pos (by norm_num)
  obtain ⟨h1, h2⟩ := weighted_vote_follows_one_judge _ hp h0 h hpos hneg
  exact ⟨h1, by rw [h2]; norm_num⟩

/-- A judge with `p = 1/2` has weight `0`. -/
example : Real.log ((1 / 2 : ℝ) / (1 - 1 / 2)) = 0 := by norm_num

-- Two judges right with probability `3/4`.
private noncomputable def p2 : Fin 2 → ℝ := ![3 / 4, 3 / 4]

-- The two judges are right with probability strictly between `0` and `1`.
private theorem p2_mem (k : Fin 2) : p2 k ∈ Set.Ioo (0 : ℝ) 1 := by
  fin_cases k <;> simp [p2] <;> norm_num

-- The score of two judges right with probability `3/4`.
private theorem score_p2 (v : Fin 2 → Bool) :
    ∑ k, Real.log (p2 k / (1 - p2 k)) * (if v k then 1 else -1) =
      Real.log 3 * ((if v 0 then 1 else -1) + (if v 1 then 1 else -1)) := by
  rw [Fin.sum_univ_two]
  have e : ∀ k, p2 k / (1 - p2 k) = 3 := fun k ↦ by fin_cases k <;> norm_num [p2]
  rw [e, e]
  ring

/-- Ties: with two judges right with probability `3/4`, the rule that says `true` when the votes
disagree and the rule that says `false` then have the same error. -/
example : (judgesModel p2 fun k ↦ Set.Ioo_subset_Icc_self (p2_mem k)).risk
      (fun v ↦ v 0 || v 1) =
    (judgesModel p2 fun k ↦ Set.Ioo_subset_Icc_self (p2_mem k)).risk (fun v ↦ v 0 && v 1) := by
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hpos : ∀ (g : (Fin 2 → Bool) → Bool), (∀ v, v 0 = true → v 1 = true → g v = true) →
      ∀ v, 0 < ∑ k, Real.log (p2 k / (1 - p2 k)) * (if v k then 1 else -1) → g v = true :=
    fun g hg v hv ↦ by
      rw [score_p2] at hv
      cases h0 : v 0 <;> cases h1 : v 1 <;> simp only [h0, h1] at hv ⊢ <;> norm_num at hv <;>
        first | exact hg v h0 h1 | nlinarith
  have hneg : ∀ (g : (Fin 2 → Bool) → Bool), (∀ v, v 0 = false → v 1 = false → g v = false) →
      ∀ v, ∑ k, Real.log (p2 k / (1 - p2 k)) * (if v k then 1 else -1) < 0 → g v = false :=
    fun g hg v hv ↦ by
      rw [score_p2] at hv
      cases h0 : v 0 <;> cases h1 : v 1 <;> simp only [h0, h1] at hv ⊢ <;> norm_num at hv <;>
        first | exact hg v h0 h1 | nlinarith
  have hor := (weighted_vote_optimal_error p2 p2_mem (fun v ↦ v 0 || v 1)
    (hpos _ fun v h0 _ ↦ by simp [h0]) (hneg _ fun v h0 h1 ↦ by simp [h0, h1])).2.1
  have hand := (weighted_vote_optimal_error p2 p2_mem (fun v ↦ v 0 && v 1)
    (hpos _ fun v h0 h1 ↦ by simp [h0, h1]) (hneg _ fun v h0 _ ↦ by simp [h0])).2.1
  rw [hor, hand]

end CSLibExtTest.MachineLearning.VerifiableRewards.WeightedJudges
