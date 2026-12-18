/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.BeamSplitterFockModel
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Tactic.NormNum

/-! # Regression tests for the number-basis beam-splitter model -/

noncomputable section

namespace InformationTheory.BeamSplitterFock

open InnerProductSpace
open scoped BigOperators ComplexInnerProductSpace

private theorem oneModeCoefficient_vacuum (η : ℝ) : oneModeCoefficient η 0 0 0 0 = 1 := by
  simp [oneModeCoefficient_of_add_eq, Finset.filter_singleton]

/-- The beam splitter cannot create a photon from vacuum. -/
example (η : ℝ) : oneModeCoefficient η 0 1 0 0 = 0 :=
  oneModeCoefficient_of_add_ne η (by decide)

/-- A photon in port A sent to the discarded port carries the minus sign. -/
example (η : ℝ) : oneModeCoefficient η 0 1 1 0 = -Real.sqrt (1 - η) := by
  simp [oneModeCoefficient_of_add_eq, Finset.filter_singleton]

/-- A photon in port B sent to the retained port carries the positive sign. -/
example (η : ℝ) : oneModeCoefficient η 1 0 0 1 = Real.sqrt (1 - η) := by
  simp [oneModeCoefficient_of_add_eq, Finset.Nat.antidiagonal_succ, Finset.filter_insert,
    Finset.filter_singleton]

/-- At the identity endpoint a pair of input photons stays in its original ports. -/
example : oneModeCoefficient 1 1 1 1 1 = 1 := by
  simp [oneModeCoefficient_of_add_eq, Finset.Nat.antidiagonal_succ, Finset.filter_insert,
    Finset.filter_singleton, Finset.sum_insert]

/-- At the balanced splitter the two paths to one photon in each port cancel. -/
example : oneModeCoefficient (1 / 2) 1 1 1 1 = 0 := by
  have h : (1 : ℝ) - (2 : ℝ)⁻¹ = 2⁻¹ := by norm_num
  simp [oneModeCoefficient_of_add_eq, Finset.Nat.antidiagonal_succ, Finset.filter_insert,
    Finset.filter_singleton, Finset.sum_insert, h, mul_comm]

/-- Bunching the same input into the retained port has a `√2` factorial factor. -/
example (η : ℝ) : oneModeCoefficient η 2 0 1 1 =
    Real.sqrt 2 * (Real.sqrt η * Real.sqrt (1 - η)) := by
  norm_num [oneModeCoefficient_of_add_eq, Finset.Nat.antidiagonal_succ, Finset.filter_insert,
    Finset.filter_singleton, Nat.factorial]

/-- With zero modes the amplitude is the empty product. -/
example (η : ℝ) (k e a b : NumberIndex 0) : coefficient η k e a b = 1 := by
  simp [coefficient_eq_prod]

/-- The separate reflected amplitudes multiply in two modes. -/
example (η : ℝ) : coefficient η (0 : NumberIndex 2) 1 1 0 = (Real.sqrt (1 - η)) ^ 2 := by
  simp [coefficient_eq_prod, oneModeCoefficient_of_add_eq, Finset.filter_singleton, pow_two]

private theorem vacuumRankOne_entry {n : ℕ} (k l : NumberIndex n) :
    entry (rankOne ℂ (numberKet (0 : NumberIndex n)) (numberKet 0)) k l =
      if k = 0 ∧ l = 0 then 1 else 0 := by
  simp only [entry_eq_inner, inner_right_rankOne_apply, inner_numberKet]
  by_cases hk : k = 0 <;> by_cases hl : l = 0 <;> simp [hk, hl, eq_comm]

private def vacuum (n : ℕ) : State n where
  op := rankOne ℂ (numberKet (0 : NumberIndex n)) (numberKet 0)
  positive := isPositive_rankOne_self _
  hasSum_diagonal := by
    simpa [vacuumRankOne_entry, Complex.one_re, Complex.zero_re, apply_ite Complex.re] using
      (hasSum_ite_eq (0 : NumberIndex n) (1 : ℝ))

private theorem vacuum_entry {n : ℕ} (k l : NumberIndex n) :
    entry (vacuum n).op k l = if k = 0 ∧ l = 0 then 1 else 0 :=
  vacuumRankOne_entry k l

/-- The one-mode vacuum has a diagonal of mass one, supported only at occupation zero. -/
example (k : NumberIndex 1) : entry (vacuum 1).op k k = if k = 0 then 1 else 0 := by
  simp [vacuum_entry]

/-- Weighting the one-mode vacuum diagonal by the occupation gives the zero series. -/
example : (vacuum 1).FiniteEnergy := by
  rw [State.finiteEnergy_iff]
  convert (summable_zero : Summable (fun _ : NumberIndex 1 => (0 : ℝ))) using 1
  funext k
  by_cases hk : k = 0 <;> simp [vacuum_entry, hk]

/-- The one-mode vacuum is a projection, so its spectral entropy is zero. -/
example : (vacuum 1).entropy = 0 := by
  have hid : IsIdempotentElem (vacuum 1).op :=
    isIdempotentElem_rankOne_self (norm_numberKet (0 : NumberIndex 1))
  have hs : spectrum ℂ (vacuum 1).op ⊆ {0, 1} :=
    (isIdempotentElem_iff_spectrum_subset ℂ _ (vacuum 1).positive.isSelfAdjoint.isStarNormal).mp hid
  have hcalc : cfc (fun z : ℂ => (Real.negMulLog z.re : ℂ)) (vacuum 1).op = 0 := by
    rw [← cfc_const_zero ℂ (vacuum 1).op]
    apply cfc_congr
    intro z hz
    have h := hs hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl <;> simp
  simp [State.entropy_eq_tsum, hcalc, entry_eq_inner]

private theorem vacuumBlock {n : ℕ} (η : ℝ) (k l e : NumberIndex n) :
    outputBlock η (vacuum n) (vacuum n) k l e =
      if k = 0 ∧ l = 0 ∧ e = 0 then 1 else 0 := by
  classical
  rw [outputBlock_eq_sum]
  by_cases h : k = 0 ∧ l = 0 ∧ e = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h
    have hzero : (fun _ : Fin n => (0 : ℕ)) = (0 : NumberIndex n) := rfl
    have hsub : (0 : NumberIndex n) - 0 = 0 := rfl
    simp [vacuum_entry, coefficient_eq_prod, hzero, hsub, oneModeCoefficient_vacuum]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    simp only [vacuum_entry]
    split_ifs with hA hB
    · exfalso
      apply h
      have hk : k + e = 0 := by
        funext j
        simpa [hA.1, Pi.sub_apply] using congrFun hB.1 j
      have hl : l + e = 0 := by
        funext j
        simpa [hA.2, Pi.sub_apply] using congrFun hB.2 j
      refine ⟨funext fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩
      · exact (Nat.add_eq_zero_iff.mp (congrFun hk j)).1
      · exact (Nat.add_eq_zero_iff.mp (congrFun hl j)).1
      · exact (Nat.add_eq_zero_iff.mp (congrFun hk j)).2
    all_goals simp

/-- In one mode the vacuum discarded series actually converges, including at off-diagonal entries. -/
example (η : ℝ) : IsBeamSplitterOutput η (vacuum 1) (vacuum 1) (vacuum 1) := by
  refine (isBeamSplitterOutput_iff _ _ _ _).mpr ?_
  intro k l
  rw [vacuum_entry]
  split_ifs with h
  · refine (hasSum_ite_eq (0 : NumberIndex 1) (1 : ℂ)).congr_fun fun e => ?_
    simp [vacuumBlock, h.1, h.2]
  · refine (hasSum_zero : HasSum (fun _ : NumberIndex 1 => (0 : ℂ)) 0).congr_fun fun e => ?_
    simp [vacuumBlock, ← and_assoc, h]

/-- A client of the public condition can recover summability even for off-diagonal entries. -/
example {n : ℕ} {η : ℝ} {A B C : State n} (h : IsBeamSplitterOutput η A B C)
    (k l : NumberIndex n) : Summable (outputBlock η A B k l) :=
  ((isBeamSplitterOutput_iff η A B C).mp h k l).summable

#print axioms State
#print axioms State.FiniteEnergy
#print axioms State.entropy
#print axioms IsBeamSplitterOutput
#print axioms inner_numberKet
#print axioms norm_numberKet
#print axioms entry_eq_inner
#print axioms State.finiteEnergy_iff
#print axioms State.entropy_eq_tsum
#print axioms oneModeCoefficient_of_add_ne
#print axioms oneModeCoefficient_of_add_eq
#print axioms coefficient_eq_prod
#print axioms outputBlock_eq_sum
#print axioms isBeamSplitterOutput_iff

end InformationTheory.BeamSplitterFock
