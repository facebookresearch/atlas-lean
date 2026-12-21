/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.WeightedNearestNeighbor
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tests for modality weights and directed WNN similarity

Three cells have one-dimensional profiles `(0,1,3)` in the first modality and `(0,3,1)` in
the second. Their rankings actually differ. A separate three-modality score table checks the
off-diagonal normalization against exact rational weights.
-/

noncomputable section

namespace DomainsTest.Biology.Omics.WeightedNearestNeighbor

open Domains.Biology.Omics.WeightedNearestNeighbor Finset

-- A single modality still has a first neighbor, a prediction, and a kernel. None of the four
-- normalized APIs should elaborate: there is no distinct modality for a cross prediction.
example (D : Data Unit (fun _ => ℝ) 1 0) :
    D.affinity () 0 (D.prediction () () 0) = 1 := by
  fail_if_success let _ : ℝ := weightOf (fun _ _ : Unit => 0) ()
  fail_if_success let _ : ℝ := D.modalityWeight 0 ()
  fail_if_success let _ : ℝ := D.weightedAffinity 0 2
  fail_if_success let _ : Prop := D.IsWNNNeighborhood 0 {2}
  simp [Data.prediction_eq_average]

private def profile (m : Bool) (i : Fin 3) : ℝ :=
  if i = 0 then 0 else if (i = 1) = (m = false) then 1 else 3

private def ranking (m : Bool) (i : Fin 3) : Fin 2 ≃ {j : Fin 3 // j ≠ i} :=
  (if (i = 2) = (m = false) then Equiv.swap 0 1 else Equiv.refl _).trans (finSuccAboveEquiv i)

private theorem rank_order (m : Bool) (i : Fin 3) :
    Monotone fun a => dist (profile m i) (profile m (ranking m i a).val) := by
  intro a b hab
  cases m <;> fin_cases i <;> fin_cases a <;> fin_cases b <;> first
    | exact le_rfl
    | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) hab)
    | norm_num [profile, ranking, Equiv.swap_apply_def, finSuccAboveEquiv, Fin.succAbove, Real.dist_eq]

private def fixture (k : ℕ) (hk : k + 1 ≤ 2) : Data Bool (fun _ => ℝ) 1 k where
  profile := profile
  rank := ranking
  ordered := rank_order
  enough := hk
  bandwidth m i := dist (profile m i) (profile m (ranking m i 0).val) + 2
  bandwidth_gt _ _ := lt_add_of_pos_right _ (by norm_num)
  ε := 1 / 10000
  ε_pos := by norm_num

private abbrev toy := fixture 0 (by decide)

-- For the same target, changing only the predicting modality changes the single-neighbor mean.
example : toy.prediction false false 0 = 1 ∧ toy.prediction false true 0 = 3 := by
  simp only [Data.prediction_eq_average, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  norm_num [fixture, profile, ranking, finSuccAboveEquiv, Equiv.swap_apply_def, Fin.succAbove]

-- With two neighbors the predictor is an average, not a sum or a first-neighbor lookup.
example : (fixture 1 (by decide)).prediction false true 0 = 2 := by
  simp only [Data.prediction_eq_average, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  norm_num [fixture, profile, ranking, finSuccAboveEquiv, Equiv.swap_apply_def, Fin.succAbove,
    smul_eq_mul]

-- Positive offset, inside the plateau, at the boundary, and one bandwidth-gap beyond it.
example : toy.localConnectivity false 0 = 1 ∧ toy.affinity false 0 (1 / 2) = 1 ∧
    toy.affinity false 0 1 = 1 ∧ toy.affinity false 0 3 = Real.exp (-1) := by
  norm_num [Data.affinity, Data.localConnectivity, fixture, profile, ranking, finSuccAboveEquiv,
    Equiv.swap_apply_def, Fin.succAbove, Real.dist_eq]

-- A perfect within prediction and a distinctly worse cross prediction; epsilon is additive
-- and only in the denominator, not a maximum and not an offset on the numerator.
example : toy.affinityRatio 0 false true = 1 / (Real.exp (-1) + 1 / 10000) := by
  simp only [Data.affinityRatio, Data.predictionAffinity, Data.prediction_eq_average,
    Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  norm_num [Data.affinity, Data.localConnectivity, fixture, profile, ranking, finSuccAboveEquiv,
    Equiv.swap_apply_def, Fin.succAbove, Real.dist_eq]

-- A wider bandwidth for the second kernel changes its cross affinity, hence its learned weight.
private def unequalBandwidth : Data Bool (fun _ => ℝ) 1 0 :=
  { toy with
    bandwidth := fun m i => toy.localConnectivity m i + if m then 4 else 2
    bandwidth_gt := fun m i => by
      change toy.localConnectivity m i < toy.localConnectivity m i + _
      exact lt_add_of_pos_right _ (by cases m <;> norm_num) }

example : unequalBandwidth.modalityWeight 0 true < unequalBandwidth.modalityWeight 0 false := by
  simp only [Data.modalityWeight, weightOf_bool, Bool.not_true, Bool.not_false,
    div_lt_div_iff_of_pos_right (add_pos (Real.exp_pos _) (Real.exp_pos _)), Real.exp_lt_exp]
  simp only [Data.affinityRatio, Data.predictionAffinity, Data.prediction_eq_average,
    Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  norm_num [Data.affinity, Data.localConnectivity, unequalBandwidth, fixture, profile, ranking,
    finSuccAboveEquiv, Equiv.swap_apply_def, Fin.succAbove, Real.dist_eq]
  exact inv_lt_inv₀ (by positivity) (by positivity) |>.2
    (by have := Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < -(1 / 2)); linarith)

-- Deliberately large diagonal entries distinguish the pairwise softmax from a row-wise
-- softmax that counts the diagonal. The off-diagonal exponential masses are 2, 4 and 2.
private def scores (m n : Fin 3) : ℝ :=
  if m = n then 100 else if m = 1 ∧ n = 0 then Real.log 3 else 0

example : weightOf scores 0 = 1 / 4 ∧ weightOf scores 1 = 1 / 2 ∧ weightOf scores 2 = 1 / 4 := by
  have h₀ : (univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have h₁ : (univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have h₂ : (univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  simp only [weightOf, Fin.sum_univ_three, rowMass, h₀, h₁, h₂]
  norm_num [sum_pair, scores, Real.exp_log]

-- Renaming profile coordinates by independent, non-origin-fixing translations moves the
-- predictions but does not move edge scores. This exercises the affine part of invariance.
private def shift (m : Bool) : ℝ ≃ᵢ ℝ := IsometryEquiv.addRight (if m then -7 else 5)

example : (toy.mapIsometry shift).prediction false true 0 = 8 := by
  rw [Data.prediction_mapIsometry, Data.prediction_eq_average]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  norm_num [shift, IsometryEquiv.addRight, fixture, profile, ranking, finSuccAboveEquiv,
    Equiv.swap_apply_def, Fin.succAbove]

example : (toy.mapIsometry shift).weightedAffinity 0 2 = toy.weightedAffinity 0 2 :=
  toy.weightedAffinity_mapIsometry shift 0 2

private theorem equalWeights (i : Fin 3) (m : Bool) : toy.modalityWeight i m = 1 / 2 := by
  have h : toy.affinityRatio i true false = toy.affinityRatio i false true := by
    simp only [Data.affinityRatio, Data.predictionAffinity, Data.prediction_eq_average,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    fin_cases i <;> norm_num [Data.affinity, Data.localConnectivity, fixture, profile, ranking,
      finSuccAboveEquiv, Equiv.swap_apply_def, Fin.succAbove, Real.dist_eq]
  cases m <;> simp only [Data.modalityWeight, weightOf_bool, Bool.not_true, Bool.not_false, h] <;>
    rw [div_eq_div_iff (by positivity) (by norm_num)] <;> ring

-- At the focal cell the two non-self candidates tie, both strictly below the self-score.
private theorem edgeAtZero (j : Fin 3) (hj : j ≠ 0) :
    toy.weightedAffinity 0 j = (1 + Real.exp (-1)) / 2 := by
  fin_cases j
  · exact (hj rfl).elim
  all_goals
    simp only [Data.weightedAffinity, Fintype.sum_bool, equalWeights]
    norm_num [Data.affinity, Data.localConnectivity, fixture, profile, ranking, finSuccAboveEquiv,
      Equiv.swap_apply_def, Fin.succAbove, Real.dist_eq]
    ring

example : toy.weightedAffinity 0 1 < toy.weightedAffinity 1 0 := by
  rw [edgeAtZero _ (by decide)]
  simp only [Data.weightedAffinity, Fintype.sum_bool, equalWeights]
  norm_num [Data.affinity, Data.localConnectivity, fixture, profile, ranking, finSuccAboveEquiv,
    Equiv.swap_apply_def, Fin.succAbove, Real.dist_eq]
  have := Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < -(1 / 2))
  linarith

example : toy.IsWNNNeighborhood 0 {1} ∧ toy.IsWNNNeighborhood 0 {2} := by
  have valid (a : Fin 3) (ha : a ≠ 0) (hc : a ∈ toy.candidates 0) :
      toy.IsWNNNeighborhood 0 {a} := by
    have hpool : 1 ≤ (toy.candidates 0).card := card_pos.mpr ⟨a, hc⟩
    apply (toy.isWNNNeighborhood_iff_isTopKAmong 0 {a} hpool).2
    refine ⟨singleton_subset_iff.mpr hc, by simp [min_eq_left hpool], ?_⟩
    intro x hx b hb _
    have hx' := mem_singleton.mp hx
    subst x
    have hb' : b ≠ 0 := fun e => toy.notMem_candidates_self 0 (e ▸ hb)
    rw [edgeAtZero _ ha, edgeAtZero _ hb']
  constructor
  · apply valid _ (by decide)
    exact (toy.mem_candidates_iff ..).2 ⟨false, 0, by decide, by decide⟩
  · apply valid _ (by decide)
    exact (toy.mem_candidates_iff ..).2 ⟨true, 0, by decide, by decide⟩

-- All profiles coincide, including those of distinct cells. This family also lets us test
-- the exact 200-neighbor candidate cutoff without evaluating any exponential numerically.
private def coincident (N : ℕ) (k : ℕ := 0) (hk : k + 1 ≤ N + 1 := by omega) :
    Data Bool (fun _ => ℝ) N k where
  profile _ _ := 0
  rank _ i := finSuccAboveEquiv i
  ordered _ _ := by simp [Monotone]
  enough := hk
  bandwidth _ _ := 1
  bandwidth_gt _ _ := by simp
  ε := 1 / 10000
  ε_pos := by norm_num

example : (coincident 0).localConnectivity false 0 = 0 ∧
    (coincident 0).affinityRatio 0 false true = 10000 / 10001 := by
  simp only [Data.affinityRatio, Data.predictionAffinity, Data.prediction_eq_average,
    Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  norm_num [Data.affinity, Data.localConnectivity, coincident]

private theorem last_not_candidate : (201 : Fin 202) ∉ (coincident 200).candidates 0 := by
  intro h
  obtain ⟨m, a, ha, he⟩ := ((coincident 200).mem_candidates_iff ..).1 h
  change (0 : Fin 202).succAbove a = 201 at he
  rw [Fin.succAbove_zero_apply] at he
  have hval := congrArg Fin.val he
  change a.val + 1 = 201 at hval
  omega

example : (200 : Fin 202) ∈ (coincident 200).candidates 0 ∧
    (201 : Fin 202) ∉ (coincident 200).candidates 0 :=
  ⟨((coincident 200).mem_candidates_iff ..).2 ⟨false, 199, by decide, rfl⟩, last_not_candidate⟩

-- The two rankings coincide. Asking for 201 neighbors cannot return a truncated neighborhood:
-- the candidate pool misses cell 201 as well as the focal cell.
example : ¬ ∃ s, (coincident 200 200).IsWNNNeighborhood 0 s := by
  let D := coincident 200 200
  have hsub : D.candidates 0 ⊂ univ.erase (0 : Fin 202) := by
    refine ⟨fun x hx => mem_erase.mpr ⟨?_, mem_univ _⟩, fun h => ?_⟩
    · rintro rfl
      exact D.notMem_candidates_self 0 hx
    · exact last_not_candidate (h (show (201 : Fin 202) ∈ univ.erase 0 by decide))
  have hc := card_lt_card hsub
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hc
  exact fun h => (not_le_of_gt hc) ((D.exists_isWNNNeighborhood_iff 0).1 h)

end DomainsTest.Biology.Omics.WeightedNearestNeighbor
