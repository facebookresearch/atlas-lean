/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.MaxTwoSatSemidefiniteRelaxation

/-!
# Tests for the semidefinite relaxation of weighted MAX-2SAT

The three conclusions of `semidefinite_relaxation_isGreatest_and_upper_bound` on a concrete
two-variable instance with an empty, a unary, a binary and a second unary clause occurrence
and occurrence-varying weights.
-/

namespace CSLibExtTest.ComputerScience.MaxTwoSatSemidefiniteRelaxation

open MetaMathlibExt.Complexity.NPComplete.MaxTwoSat.Relaxation
open Cslib.Logic.LegacyPL
open scoped NNReal

/-- A two-variable instance with empty, unary and binary clause occurrences. -/
private def testInstance
    : MetaMathlibExt.Complexity.NPComplete.MaxTwoSat.MaxTwoSatInstance :=
  (2, [[(0, true)], [(0, true), (1, false)], [], [(1, true)]], 1)

private theorem test_wellFormed :
    MetaMathlibExt.Complexity.NPComplete.MaxTwoSat.WellFormed testInstance := by
  unfold MetaMathlibExt.Complexity.NPComplete.MaxTwoSat.WellFormed testInstance
  decide

/-- Occurrence-varying weights. -/
private def testWeight : Fin testInstance.2.1.length → ℝ≥0 :=
  fun k => ⟨(k.val : ℝ) + 1, add_nonneg (Nat.cast_nonneg _) zero_le_one⟩

/-- Mixed signs: reference `-1`, first variable `1`, second variable `-1`. -/
private def mixedSigns : Option (Fin testInstance.1) → ℝ
  | none => -1
  | some x => if x.val = 0 then 1 else -1

private theorem mixedSigns_mem :
    ∀ i, mixedSigns i = 1 ∨ mixedSigns i = -1 := by
  intro i
  cases i with
  | none => exact Or.inr rfl
  | some x =>
      by_cases h : x.val = 0
      · simp [mixedSigns, h]
      · simp [mixedSigns, h]

/-- Mixed assignment: `false` for `0`, `true` for `1`. -/
private def mixedAssign : Fin testInstance.1 → Bool :=
  fun x => decide (x.val = 1)

private theorem signAssignment_mixed :
    signAssignment testInstance mixedSigns = mixedAssign := by
  have h1 : testInstance.1 = 2 := rfl
  funext x
  simp only [signAssignment, mixedSigns, mixedAssign]
  have hx : x.val = 0 ∨ x.val = 1 := by
    have hk : x.val < 2 := h1 ▸ x.isLt
    omega
  have hne : (1 : ℝ) ≠ -1 := by norm_num
  rcases hx with h0 | h1v
  · simp [h0, hne]
  · simp [h1v]

private theorem all_true_eq :
    satisfiedWeight testInstance testWeight (fun _ => true) = 7 := by
  have hlen : testInstance.2.1.length = 4 := rfl
  unfold satisfiedWeight
  classical
  change (∑ k : Fin 4, if CNFClause.Satisfies
      (fun x => if _ : x < 2 then true else false)
      (testInstance.2.1.get ⟨k.val, hlen.symm ▸ k.isLt⟩)
    then ((k.val : ℝ) + 1) else 0) = 7
  rw [Fin.sum_univ_four]
  have g0 : testInstance.2.1.get
      ⟨(0 : Fin 4).val, hlen.symm ▸ (0 : Fin 4).isLt⟩ = [(0, true)] := rfl
  have g1 : testInstance.2.1.get ⟨(1 : Fin 4).val, hlen.symm ▸ (1 : Fin 4).isLt⟩ =
      [(0, true), (1, false)] := rfl
  have g2 : testInstance.2.1.get ⟨(2 : Fin 4).val, hlen.symm ▸ (2 : Fin 4).isLt⟩ =
      ([] : CNFClause) := rfl
  have g3 : testInstance.2.1.get
      ⟨(3 : Fin 4).val, hlen.symm ▸ (3 : Fin 4).isLt⟩ = [(1, true)] := rfl
  rw [g0, g1, g2, g3]
  have s0 : CNFClause.Satisfies
      (fun x => if _ : x < 2 then true else false) [(0, true)] := by
    unfold CNFClause.Satisfies CNFLiteral.Satisfies
    decide
  have s1 : CNFClause.Satisfies
      (fun x => if _ : x < 2 then true else false)
      [(0, true), (1, false)] := by
    unfold CNFClause.Satisfies CNFLiteral.Satisfies
    decide
  have ns2 : ¬ CNFClause.Satisfies
      (fun x => if _ : x < 2 then true else false) ([] : CNFClause) := by
    unfold CNFClause.Satisfies CNFLiteral.Satisfies
    decide
  have s3 : CNFClause.Satisfies
      (fun x => if _ : x < 2 then true else false) [(1, true)] := by
    unfold CNFClause.Satisfies CNFLiteral.Satisfies
    decide
  simp only [s0, s1, ns2, s3, ite_true, ite_false]
  norm_num

private theorem mixed_eq :
    satisfiedWeight testInstance testWeight mixedAssign = 4 := by
  have hlen : testInstance.2.1.length = 4 := rfl
  unfold satisfiedWeight mixedAssign
  classical
  change (∑ k : Fin 4, if CNFClause.Satisfies
      (fun x => if _ : x < 2 then decide (x = 1) else false)
      (testInstance.2.1.get ⟨k.val, hlen.symm ▸ k.isLt⟩)
    then ((k.val : ℝ) + 1) else 0) = 4
  rw [Fin.sum_univ_four]
  have g0 : testInstance.2.1.get
      ⟨(0 : Fin 4).val, hlen.symm ▸ (0 : Fin 4).isLt⟩ = [(0, true)] := rfl
  have g1 : testInstance.2.1.get ⟨(1 : Fin 4).val, hlen.symm ▸ (1 : Fin 4).isLt⟩ =
      [(0, true), (1, false)] := rfl
  have g2 : testInstance.2.1.get ⟨(2 : Fin 4).val, hlen.symm ▸ (2 : Fin 4).isLt⟩ =
      ([] : CNFClause) := rfl
  have g3 : testInstance.2.1.get
      ⟨(3 : Fin 4).val, hlen.symm ▸ (3 : Fin 4).isLt⟩ = [(1, true)] := rfl
  rw [g0, g1, g2, g3]
  have ns0 : ¬ CNFClause.Satisfies
      (fun x => if _ : x < 2 then decide (x = 1) else false)
      [(0, true)] := by
    unfold CNFClause.Satisfies CNFLiteral.Satisfies
    decide
  have ns1 : ¬ CNFClause.Satisfies
      (fun x => if _ : x < 2 then decide (x = 1) else false)
      [(0, true), (1, false)] := by
    unfold CNFClause.Satisfies CNFLiteral.Satisfies
    decide
  have ns2 : ¬ CNFClause.Satisfies
      (fun x => if _ : x < 2 then decide (x = 1) else false)
      ([] : CNFClause) := by
    unfold CNFClause.Satisfies CNFLiteral.Satisfies
    decide
  have s3 : CNFClause.Satisfies
      (fun x => if _ : x < 2 then decide (x = 1) else false)
      [(1, true)] := by
    unfold CNFClause.Satisfies CNFLiteral.Satisfies
    decide
  simp only [ns0, ns1, ns2, s3, ite_true, ite_false]
  norm_num

private theorem upper_le (a : Fin testInstance.1 → Bool) :
    satisfiedWeight testInstance testWeight a ≤ 7 := by
  have hlen : testInstance.2.1.length = 4 := rfl
  have h1 : testInstance.1 = 2 := rfl
  unfold satisfiedWeight
  classical
  change (∑ k : Fin 4, if CNFClause.Satisfies
      (fun x => if h : x < 2 then a ⟨x, h1 ▸ h⟩ else false)
      (testInstance.2.1.get ⟨k.val, hlen.symm ▸ k.isLt⟩)
    then ((k.val : ℝ) + 1) else 0) ≤ 7
  rw [Fin.sum_univ_four]
  have g0 : testInstance.2.1.get
      ⟨(0 : Fin 4).val, hlen.symm ▸ (0 : Fin 4).isLt⟩ = [(0, true)] := rfl
  have g1 : testInstance.2.1.get ⟨(1 : Fin 4).val, hlen.symm ▸ (1 : Fin 4).isLt⟩ =
      [(0, true), (1, false)] := rfl
  have g2 : testInstance.2.1.get ⟨(2 : Fin 4).val, hlen.symm ▸ (2 : Fin 4).isLt⟩ =
      ([] : CNFClause) := rfl
  have g3 : testInstance.2.1.get
      ⟨(3 : Fin 4).val, hlen.symm ▸ (3 : Fin 4).isLt⟩ = [(1, true)] := rfl
  rw [g0, g1, g2, g3]
  have ns2 : ¬ CNFClause.Satisfies
      (fun x => if h : x < 2 then a ⟨x, h1 ▸ h⟩ else false)
      ([] : CNFClause) := by
    unfold CNFClause.Satisfies CNFLiteral.Satisfies
    simp
  simp only [ns2, ite_false]
  have b0 : (if CNFClause.Satisfies
      (fun x => if h : x < 2 then a ⟨x, h1 ▸ h⟩ else false) [(0, true)]
    then (((0 : Fin 4).val : ℝ) + 1) else 0) ≤
    (((0 : Fin 4).val : ℝ) + 1) := by
    split_ifs with h
    · exact le_refl _
    · positivity
  have b1 : (if CNFClause.Satisfies
      (fun x => if h : x < 2 then a ⟨x, h1 ▸ h⟩ else false)
      [(0, true), (1, false)]
    then (((1 : Fin 4).val : ℝ) + 1) else 0) ≤
    (((1 : Fin 4).val : ℝ) + 1) := by
    split_ifs with h
    · exact le_refl _
    · positivity
  have b3 : (if CNFClause.Satisfies
      (fun x => if h : x < 2 then a ⟨x, h1 ▸ h⟩ else false) [(1, true)]
    then (((3 : Fin 4).val : ℝ) + 1) else 0) ≤
    (((3 : Fin 4).val : ℝ) + 1) := by
    split_ifs with h
    · exact le_refl _
    · positivity
  have hle : (if CNFClause.Satisfies
      (fun x => if h : x < 2 then a ⟨x, h1 ▸ h⟩ else false) [(0, true)]
    then (((0 : Fin 4).val : ℝ) + 1) else 0) +
    (if CNFClause.Satisfies
      (fun x => if h : x < 2 then a ⟨x, h1 ▸ h⟩ else false)
      [(0, true), (1, false)]
    then (((1 : Fin 4).val : ℝ) + 1) else 0) + 0 +
    (if CNFClause.Satisfies
      (fun x => if h : x < 2 then a ⟨x, h1 ▸ h⟩ else false) [(1, true)]
    then (((3 : Fin 4).val : ℝ) + 1) else 0) ≤
    ((((0 : Fin 4).val : ℝ) + 1) + (((1 : Fin 4).val : ℝ) + 1) + 0 +
      (((3 : Fin 4).val : ℝ) + 1)) := by
    gcongr
  have heq : ((((0 : Fin 4).val : ℝ) + 1) + (((1 : Fin 4).val : ℝ) + 1) + 0 +
    (((3 : Fin 4).val : ℝ) + 1)) = 7 := by
    norm_num [Fin.val_zero, Fin.val_one]
  linarith [hle, heq]

private theorem max_eq :
    maximumSatisfiedWeight testInstance testWeight = 7 := by
  have hg : IsGreatest
      (Set.range (satisfiedWeight testInstance testWeight)) 7 := by
    constructor
    · exact ⟨fun _ => true, all_true_eq⟩
    · intro b hb
      obtain ⟨a, rfl⟩ := hb
      exact upper_le a
  unfold maximumSatisfiedWeight
  exact hg.csSup_eq

/-- On all-ones signs the SDP objective equals the satisfied weight of the all-true
assignment. -/
example : sdpObjective testInstance testWeight (fun _ _ => (1 : ℝ) * 1) =
    satisfiedWeight testInstance testWeight fun _ => true := by
  have h := semidefinite_relaxation_isGreatest_and_upper_bound testInstance
    test_wellFormed testWeight
  have h1 := h.1 (fun _ => (1 : ℝ)) (fun _ => Or.inl rfl)
  have hsign : signAssignment testInstance (fun _ => (1 : ℝ)) = fun _ => true := by
    funext x
    simp [signAssignment]
  rw [hsign] at h1
  exact h1

/-- On all-ones signs the SDP objective is `7`. -/
example : sdpObjective testInstance testWeight (fun _ _ => (1 : ℝ) * 1) = 7 := by
  have h := semidefinite_relaxation_isGreatest_and_upper_bound testInstance
    test_wellFormed testWeight
  have h1 := h.1 (fun _ => (1 : ℝ)) (fun _ => Or.inl rfl)
  have hsign : signAssignment testInstance (fun _ => (1 : ℝ)) = fun _ => true := by
    funext x
    simp [signAssignment]
  rw [hsign] at h1
  rw [h1]
  exact all_true_eq

/-- On mixed signs with reference `-1` the SDP objective equals the satisfied weight
of the mixed assignment, which is `4`. -/
example : sdpObjective testInstance testWeight
    (fun i j => mixedSigns i * mixedSigns j) = 4 := by
  have h := semidefinite_relaxation_isGreatest_and_upper_bound testInstance
    test_wellFormed testWeight
  have h1 := h.1 mixedSigns mixedSigns_mem
  rw [signAssignment_mixed] at h1
  rw [h1]
  exact mixed_eq

/-- The relaxation optimum is attained on the test instance. -/
example : IsGreatest (relaxationValues testInstance testWeight)
    (relaxationValue testInstance testWeight) :=
  (semidefinite_relaxation_isGreatest_and_upper_bound testInstance test_wellFormed
    testWeight).2.1

/-- The maximum satisfied weight is bounded by the relaxation value on the test instance. -/
example : maximumSatisfiedWeight testInstance testWeight ≤
    relaxationValue testInstance testWeight :=
  (semidefinite_relaxation_isGreatest_and_upper_bound testInstance test_wellFormed
    testWeight).2.2

/-- The maximum satisfied weight on the test instance is `7`. -/
example : maximumSatisfiedWeight testInstance testWeight = 7 := max_eq

/-- The relaxation value on the test instance is at least `7`. -/
example : 7 ≤ relaxationValue testInstance testWeight := by
  have hle := (semidefinite_relaxation_isGreatest_and_upper_bound testInstance
    test_wellFormed testWeight).2.2
  rw [max_eq] at hle
  exact hle

end CSLibExtTest.ComputerScience.MaxTwoSatSemidefiniteRelaxation
