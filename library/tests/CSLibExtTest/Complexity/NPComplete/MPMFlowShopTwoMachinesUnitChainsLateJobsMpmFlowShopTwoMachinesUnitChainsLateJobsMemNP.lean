/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsLateJobsMpmFlowShopTwoMachinesUnitChainsLateJobsMemNP
import Mathlib.Tactic.FinCases

/-!
# Tests for NP membership of the two-machine MPM flow shop
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsLateJobs

open BitstringEncoding ComplexityTheory
open MPMOpenShopTwoMachinesUnitChainsLateJobs
  (MPMOpenShopTwoMachinesUnitChainsLateJobsInstance WellFormed)
open MultipurposeFlowShopPrecedenceMakespan
  (IsPrecedenceSchedule IsMPMFlowShopSchedule StagesWellFormed Prec completionTime)
open F3UnitChainsLateJobs (ChainsWellFormed)

private def exampleInstance (budget : ℕ) : MPMOpenShopTwoMachinesUnitChainsLateJobsInstance :=
  ([[0], [1]], [2, 3], [(0, 1)], budget)

private theorem example_wellFormed (budget : ℕ) : WellFormed (exampleInstance budget) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [exampleInstance, StagesWellFormed]
  · simp [exampleInstance]
  · refine ⟨by simp [exampleInstance], ?_, ?_, ?_, ?_⟩
    · simp [exampleInstance]
    · simp [exampleInstance]
    · simp [exampleInstance]
    · intro j h
      have increasing {u v : ℕ} (h : Relation.TransGen
          (fun a b : ℕ => (a, b) ∈ (exampleInstance budget).2.2.1) u v) : u < v := by
        induction h with
        | single h =>
          simp [exampleInstance] at h
          omega
        | tail _ he ih =>
          simp [exampleInstance] at he
          omega
      exact (lt_irrefl j) (increasing h)

private theorem example_feasible :
    MPMFlowShopTwoMachinesUnitChainsLateJobsFeasible (exampleInstance 1) := by
  let σ (j s : Fin 2) := j.val * 2 + s.val
  let a (_ : Fin 2) (s : Fin 2) := s
  refine ⟨σ, a, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro j s
    fin_cases s <;> decide
  · intro j s hs
    change j.val * 2 + s.val + 1 ≤ j.val * 2 + (s.val + 1)
    omega
  · intro j s k t hdiff he
    change s = t at he
    subst t
    have hj : j ≠ k := fun h => hdiff (by subst k; rfl)
    rw [Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.disjoint_singleton]
    change j.val * 2 + s.val ≠ k.val * 2 + s.val
    intro e
    exact hj (Fin.ext (by omega))
  · intro j k he s
    change ((j.val, k.val) : ℕ × ℕ) ∈ [(0, 1)] at he
    simp at he
    have h₁ : j = (0 : Fin 2) := Fin.ext he.1
    have h₂ : k = (1 : Fin 2) := Fin.ext he.2
    subst j k
    refine Finset.sup_le fun t _ => ?_
    have ht : t.val < 2 := t.isLt
    change 0 * 2 + t.val + 1 ≤ 1 * 2 + s.val
    omega
  · decide

private theorem example_infeasible :
    ¬ MPMFlowShopTwoMachinesUnitChainsLateJobsFeasible (exampleInstance 0) := by
  rintro ⟨σ, a, hs, hlate⟩
  have hc : 3 < completionTime (fun _ _ => 1) σ (1 : Fin 2) := by
    have h0 : σ (0 : Fin 2) (0 : Fin 2) + 1 ≤ σ (0 : Fin 2) (1 : Fin 2) :=
      hs.1.2.1 (0 : Fin 2) (0 : Fin 2) (by decide)
    have h1 : σ (1 : Fin 2) (0 : Fin 2) + 1 ≤ σ (1 : Fin 2) (1 : Fin 2) :=
      hs.1.2.1 (1 : Fin 2) (0 : Fin 2) (by decide)
    have hp : completionTime (fun _ _ => 1) σ (0 : Fin 2) ≤ σ (1 : Fin 2) (0 : Fin 2) :=
      hs.2 (0 : Fin 2) (1 : Fin 2) (by change ((0, 1) : ℕ × ℕ) ∈ [(0, 1)]; simp) (0 : Fin 2)
    have sup (j : Fin (exampleInstance 0).2.1.length) :
        σ j (1 : Fin 2) + 1 ≤ completionTime (fun _ _ => 1) σ j :=
      Finset.le_sup (f := fun s => σ j s + 1) (Finset.mem_univ (1 : Fin 2))
    have := sup (0 : Fin 2)
    have := sup (1 : Fin 2)
    omega
  exact Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp hlate))
    (Finset.mem_univ (1 : Fin 2)) hc

private def emptyStagesInstance : MPMOpenShopTwoMachinesUnitChainsLateJobsInstance :=
  ([], [2, 3], [(0, 1)], 1)

private theorem verifierOnExample :
    ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool), IsPolyTime R ∧
      (∃ w : List Bool, w.length ≤ p.eval (bitEncode (exampleInstance 1)).length ∧
        R (bitEncode (exampleInstance 1), w)) ∧
      (¬ ∃ w : List Bool, w.length ≤ p.eval (bitEncode (exampleInstance 0)).length ∧
        R (bitEncode (exampleInstance 0), w)) ∧
      (¬ ∃ w : List Bool, w.length ≤ p.eval ([] : List Bool).length ∧ R ([], w)) ∧
      (¬ ∃ w : List Bool, w.length ≤ p.eval (bitEncode emptyStagesInstance).length ∧
        R (bitEncode emptyStagesInstance, w)) := by
  obtain ⟨p, R, hp, hR⟩ := mpmFlowShopTwoMachinesUnitChainsLateJobs_mem_NP
  refine ⟨p, R, hp, (hR _).mp ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simpa [mpmFlowShopTwoMachinesUnitChainsLateJobsDec] using
      And.intro (example_wellFormed 1) example_feasible
  · have he := (hR _).mpr h
    simp [mpmFlowShopTwoMachinesUnitChainsLateJobsDec, example_infeasible] at he
  · have he := (hR _).mpr h
    have hd : bitDecode (α := MPMOpenShopTwoMachinesUnitChainsLateJobsInstance) [] = none := rfl
    simp [mpmFlowShopTwoMachinesUnitChainsLateJobsDec, hd] at he
  · have he := (hR _).mpr h
    simp [mpmFlowShopTwoMachinesUnitChainsLateJobsDec, emptyStagesInstance, WellFormed,
      StagesWellFormed] at he

end MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsLateJobs
