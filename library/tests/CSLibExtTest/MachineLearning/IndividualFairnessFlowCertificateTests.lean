/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.IndividualFairnessFlowCertificate
import CSLibExt.MachineLearning.IndividualFairnessBiasAttainment
import CSLibExt.MachineLearning.IndividualFairnessBias
import MathlibExt.Probability.FiniteTransport
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SimpRw

/-!
# Individual fairness: flow certificate concrete tests

Concrete two-point test of the net-supply flow certificate.
Uses only checked public declarations and native classifier/coupling/transport terms.
-/

open scoped BigOperators Matrix
open Cslib.MachineLearning.IndividualFairness MathlibExt.Probability.FiniteTransport
open MathlibExt.Probability.MarkovMixing (tvDist)

namespace FlowCertProbe

private def d2 : Fin 2 → Fin 2 → ℝ := fun x y => if x = y then 0 else 2

private def d01 : Fin 2 → Fin 2 → ℝ := fun x y => if x = y then 0 else 1

private def s0 : Fin 2 → ℝ := fun x => if x = 0 then 1 else 0

private def t1 : Fin 2 → ℝ := fun x => if x = 1 then 1 else 0

private def hFlow : Fin 2 → Fin 2 → ℝ :=
  fun x y => if x = 0 then (if y = 0 then 1 else if y = 1 then 1 else 0) else 0

private def indM : Fin 2 → Fin 2 → ℝ := fun x o => if x = o then 1 else 0

private theorem hs0 : IsDist s0 := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [s0]
  · simp [s0]

private theorem ht1 : IsDist t1 := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [t1]
  · simp [t1]

private theorem hd2 : ∀ x y, 0 ≤ d2 x y := by
  intro x y
  fin_cases x <;> fin_cases y <;> norm_num [d2]

private theorem hd01 : ∀ x y, 0 ≤ d01 x y := by
  intro x y
  fin_cases x <;> fin_cases y <;> norm_num [d01]

private theorem hFlow_nn : ∀ x y, 0 ≤ hFlow x y := by
  intro x y
  fin_cases x <;> fin_cases y <;> norm_num [hFlow]

private theorem hFlow_net_zero : ∀ x, s0 x - t1 x ≤
    (∑ y, hFlow x y) - (∑ y, hFlow y x) := by
  intro x
  fin_cases x <;> simp [s0, t1, hFlow, Fin.sum_univ_two]

private theorem hFlow_feas : IsNetSupplyFeasible s0 t1 hFlow :=
  ⟨hFlow_nn, hFlow_net_zero⟩

private theorem hFlow_net_vals :
    ((∑ y, hFlow 0 y) - (∑ y, hFlow y 0) = 1) ∧
    ((∑ y, hFlow 1 y) - (∑ y, hFlow y 1) = -1) := by
  simp [hFlow, Fin.sum_univ_two]

private theorem hFlow_not_coupling : ¬ IsCoupling s0 t1 hFlow := by
  intro hc
  obtain ⟨_, hrow, _⟩ := hc
  have h0 := hrow 0
  simp [s0, hFlow, Fin.sum_univ_two] at h0

private theorem hFlow_row_col :
    (∑ y, hFlow 0 y) ≠ s0 0 ∨ (∑ x, hFlow x 0) ≠ t1 0 := by
  simp [s0, t1, hFlow, Fin.sum_univ_two]

private theorem hFlow_cost : transportCost d2 hFlow = 2 := by
  simp [transportCost, Fin.sum_univ_two, hFlow, d2]

private theorem hFlow_bound : maximalBias d2 s0 t1 ≤ transportCost d2 hFlow :=
  maximalBias_le_transportCost_of_feasible hd2 hFlow_feas

private theorem hFlow_bound_two : maximalBias d2 s0 t1 ≤ 2 := by
  rw [← hFlow_cost]
  exact hFlow_bound

private theorem hFlow_chain :
    maximalBias d2 s0 t1 ≤ feasibleFlowInf d2 s0 t1 ∧
      feasibleFlowInf d2 s0 t1 ≤ earthmover d2 ⟨s0, hs0⟩ ⟨t1, ht1⟩ :=
  maximalBias_le_flowInf_le_earthmover hd2 hs0 ht1

private theorem hFlow_cert_applied :
    maximalBias d2 s0 t1 ≤ 2 ∧
    feasibleFlowInf d2 s0 t1 ≤ earthmover d2 ⟨s0, hs0⟩ ⟨t1, ht1⟩ := by
  refine ⟨hFlow_bound_two, (hFlow_chain).2⟩

private theorem hZero_not_feas : ¬ IsNetSupplyFeasible s0 t1 0 := by
  intro hz
  obtain ⟨_, hnet⟩ := hz
  have h0 := hnet 0
  simp [s0, t1] at h0
  norm_num at h0

private theorem hFeas_nonempty :
    Nonempty {h : Fin 2 → Fin 2 → ℝ // IsNetSupplyFeasible s0 t1 h} :=
  nonempty_feasibleSubtype hs0 ht1

private theorem hCosts_bdd :
    BddBelow (Set.range fun h : {h : Fin 2 → Fin 2 → ℝ // IsNetSupplyFeasible s0 t1 h} =>
      transportCost d2 h.1) :=
  feasibleFlow_bddBelow hd2

private theorem value_eq01 (M : Fin 2 → Fin 2 → ℝ) :
    (s0 ᵥ* Matrix.of M) 0 - (t1 ᵥ* Matrix.of M) 0 = M 0 0 - M 1 0 := by
  simp [Matrix.vecMul, dotProduct, s0, t1]

private theorem value_le_one01 {M : Fin 2 → Fin 2 → ℝ}
    (hM : IsLipschitzFair d01 M) :
    (s0 ᵥ* Matrix.of M) 0 - (t1 ᵥ* Matrix.of M) 0 ≤ 1 := by
  rw [value_eq01]
  have hs := (hM.1 0).2
  have hn := (hM.1 0).1 1
  have h10 := (hM.1 1).1 0
  simp only [Fin.sum_univ_two] at hs
  linarith

private theorem indM_fair : IsLipschitzFair d01 indM := by
  refine ⟨fun x => ⟨fun o => ?_, ?_⟩, fun x y => ?_⟩
  · fin_cases x <;> fin_cases o <;> simp [indM]
  · fin_cases x <;> simp [indM]
  · fin_cases x <;> fin_cases y <;> norm_num [tvDist, indM, d01, Fin.sum_univ_two]

private theorem bias_d01_eq_one : maximalBias d01 s0 t1 = 1 := by
  apply le_antisymm _ _
  · exact (maximalBias_mem_Icc d01 hs0 ht1).2
  · have hbdd : BddAbove (Set.range fun M : {M : Fin 2 → Fin 2 → ℝ // IsLipschitzFair d01 M} =>
        (s0 ᵥ* Matrix.of M.1) 0 - (t1 ᵥ* Matrix.of M.1) 0) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨M, rfl⟩
      exact value_le_one01 M.2
    refine le_trans ?_ (le_ciSup hbdd ⟨indM, indM_fair⟩)
    rw [value_eq01]
    simp [indM]

private theorem attain_d01 (T : Fin 2 → ℝ) :
    ∃ M : Fin 2 → Fin 2 → ℝ, IsLipschitzFair d01 M ∧
      (s0 ᵥ* Matrix.of M) 0 - (T ᵥ* Matrix.of M) 0 = maximalBias d01 s0 T :=
  exists_isLipschitzFair_gap_eq_maximalBias hd01 hs0

private theorem attain_gap_one :
    ∃ M : Fin 2 → Fin 2 → ℝ, IsLipschitzFair d01 M ∧
      (s0 ᵥ* Matrix.of M) 0 - (t1 ᵥ* Matrix.of M) 0 = 1 := by
  obtain ⟨M, hM, hgap⟩ := attain_d01 t1
  exact ⟨M, hM, by rw [hgap, bias_d01_eq_one]⟩

end FlowCertProbe

#print axioms Cslib.MachineLearning.IndividualFairness.isCoupling_toNetSupplyFeasible
#print axioms Cslib.MachineLearning.IndividualFairness.maximalBias_le_transportCost_of_feasible
#print axioms Cslib.MachineLearning.IndividualFairness.nonempty_feasibleSubtype
#print axioms Cslib.MachineLearning.IndividualFairness.feasibleFlow_bddBelow
#print axioms Cslib.MachineLearning.IndividualFairness.maximalBias_le_flowInf_le_earthmover
#print axioms Cslib.MachineLearning.IndividualFairness.exists_isLipschitzFair_gap_eq_maximalBias
