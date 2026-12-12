/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PairwiseMetricRepresenter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Exact and degenerate examples for pairwise metric learning -/

namespace PairwiseMetricTest

open Matrix Matrix.EckartYoungFrobenius PairwiseMetric

private theorem entries_scores_cost :
    competitor = !![8/3, -4/3; -4/3, 2/3] ∧ competitor.PosSemidef ∧
    (planeSample 0).score competitor = 8/3 ∧ (planeSample 1).score competitor = 2/3 ∧
    frobSq competitor = 100/9 := by
  refine ⟨?_, competitor_certificate.1, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [competitor, vecMulVec]
  all_goals norm_num [planeSample, Pair.score, competitor, frobSq, mulVec, dotProduct, vecMulVec,
    Fin.sum_univ_two]

-- Identify the output of the actual projection theorem from its span and score certificates.
-- Its second diagonal and both off-diagonal entries are negative.
private theorem projected_competitor :
    ∃ c : Fin 2 → ℝ, let S := ∑ i, c i • (planeSample i).outer
      S = !![8/3, -2/3; -2/3, -2/3] ∧ ¬ S.PosSemidef ∧ Margins planeSample S (5/3) 0 := by
  obtain ⟨c, _, scores, hm, _⟩ := relaxed_projection planeSample competitor
    competitor_certificate.2.1
  let S := ∑ i, c i • (planeSample i).outer
  have h0 := scores 0
  have h1 := scores 1
  rw [entries_scores_cost.2.2.1] at h0
  rw [entries_scores_cost.2.2.2.1] at h1
  have sym : S 1 0 = S 0 1 := by simp [S, Fin.sum_univ_two, planeSample, Pair.outer, vecMulVec]
  have off : S 0 1 = S 1 1 := by simp [S, Fin.sum_univ_two, planeSample, Pair.outer, vecMulVec]
  change (planeSample 0).score S = _ at h0
  change (planeSample 1).score S = _ at h1
  simp [planeSample, Pair.score, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have hd : S 1 1 = -2/3 := by linarith
  refine ⟨c, ?_, ?_, hm⟩
  · change S = _
    ext i j; fin_cases i <;> fin_cases j <;> norm_num <;> linarith
  · intro hp
    have h : 0 ≤ S 1 1 := hp.diag_nonneg
    linarith

-- H is orthogonal to both sampled outer products and sends e₁ to e₂. For the competitor and
-- projection above, the actual residual (competitor minus projection) is (−2/3) • H.
private theorem both_features :
    let H : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, -2]
    (∀ k, ∑ i, ∑ j, H i j * (planeSample k).outer i j = 0) ∧
      H.mulVec ![1, 0] = ![0, 1] := by
  dsimp only
  constructor
  · intro k; fin_cases k <;> norm_num [planeSample, Pair.outer, vecMulVec, Fin.sum_univ_two]
  · ext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]

private def coincident (pos : Bool) : Pair 2 := ⟨![3, -2], ![3, -2], pos⟩

-- Every occurrence of a duplicate is priced, including a zero-difference pair at the hinge kink.
private theorem duplicated_zero (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (coincident true).outer = 0 ∧ (coincident false).score M = 0 ∧
    (coincident true).hinge M 1 = 0 ∧ (coincident false).hinge M 1 = 2 ∧
    objective 6 M (fun _ : Fin 2 => (coincident false).hinge M 1) = frobSq M + 24 := by
  simp [coincident, Pair.outer, Pair.score, Pair.hinge, objective]
  norm_num

-- With only positives, arbitrarily large thresholds remain feasible at zero cost and price six.
private theorem one_label (γ : ℝ) (h : 1 ≤ γ) :
    Margins (fun _ : Fin 1 => coincident true) 0 γ 0 ∧
      objective 6 (0 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Fin 1 → ℝ) = 0 := by
  constructor
  · intro i; simp [coincident, Pair.score]; linarith
  · simp [objective, frobSq]

-- Empty training imposes no margin restriction at any threshold; the zero matrix costs zero.
private theorem empty_sample (T : Fin 0 → Pair 2) (γ C : ℝ) :
    Margins T 0 γ 0 ∧ objective C (0 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Fin 0 → ℝ) = 0 := by
  exact ⟨fun i => Fin.elim0 i, by simp [objective, frobSq]⟩

-- Zero price does not force the least slack; negative price rewards excess slack.
private theorem nonpositive_price :
    let T := fun _ : Fin 1 => coincident true
    let M : Matrix (Fin 2) (Fin 2) ℝ := 0
    let w := fun _ : Fin 1 => (2 : ℝ)
    Margins T M 1 w ∧ Margins T M 1 0 ∧ objective 0 M w = objective 0 M (0 : Fin 1 → ℝ) ∧
      objective (-1) M w < objective (-1) M (0 : Fin 1 → ℝ) := by
  norm_num [Margins, coincident, Pair.score, objective, frobSq]

end PairwiseMetricTest
