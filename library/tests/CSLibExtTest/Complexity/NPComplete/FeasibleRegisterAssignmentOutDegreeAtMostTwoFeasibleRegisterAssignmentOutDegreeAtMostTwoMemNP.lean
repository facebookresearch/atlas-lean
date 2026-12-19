/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FeasibleRegisterAssignmentOutDegreeAtMostTwoFeasibleRegisterAssignmentOutDegreeAtMostTwoMemNP

import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.FeasibleRegisterAssignmentOutDegreeAtMostTwo

open BitstringEncoding

/-- One polynomial and verifier characterize all three branches of the decision problem. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), Cslib.Complexity.IsPolyTime R ∧
    (∀ i : FeasibleRegisterAssignment.FeasibleRegisterAssignmentInstance,
      (∃ w : List Bool, w.length ≤ p.eval (bitEncode i).length ∧ R (bitEncode i, w)) ↔
        WellFormed i ∧ FeasibleRegisterAssignment.FeasibleRegisterAssignmentFeasible i) ∧
    (∀ x, bitDecode (α := FeasibleRegisterAssignment.FeasibleRegisterAssignmentInstance) x =
      none → ¬ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w)) := by
  obtain ⟨p, R, hp, hR⟩ := feasibleRegisterAssignmentOutDegreeAtMostTwo_mem_NP
  refine ⟨p, R, hp, fun i => ?_, fun x hx => ?_⟩
  · simpa [feasibleRegisterAssignmentOutDegreeAtMostTwoDec, bitDecode_bitEncode] using
      (hR (bitEncode i)).symm
  · simpa [feasibleRegisterAssignmentOutDegreeAtMostTwoDec, hx] using (hR x).symm

/-- Vertex 1 uses vertex 0, then reuses its register. -/
private abbrev chain : FeasibleRegisterAssignment.FeasibleRegisterAssignmentInstance :=
  (2, [(1, 0)], 1, [0, 0])

private theorem chain_wellFormed : WellFormed chain := by
  have arc {a b : Fin 2} (h : (RegisterSufficiency.Graph
      (FeasibleRegisterAssignment.toRegisterSufficiency chain)).Adj a b) :
      (a : ℕ) = 1 ∧ (b : ℕ) = 0 := by
    change ((a : ℕ), (b : ℕ)) ∈ [(1, 0)] at h
    exact Prod.mk.inj (List.mem_singleton.mp h)
  have acyclic (v : Fin 2) : ¬ Relation.TransGen (RegisterSufficiency.Graph
      (FeasibleRegisterAssignment.toRegisterSufficiency chain)).Adj v v := by
    have rank {a b : Fin 2} (h : Relation.TransGen (RegisterSufficiency.Graph
        (FeasibleRegisterAssignment.toRegisterSufficiency chain)).Adj a b) :
        (b : ℕ) < a := by
      induction h with
      | single h =>
        obtain ⟨ha, hb⟩ := arc h
        omega
      | tail _ h ih =>
        obtain ⟨ha, hb⟩ := arc h
        omega
    exact fun h => (Nat.lt_irrefl _) (rank h)
  refine ⟨⟨⟨by decide, by decide, acyclic, by decide⟩, rfl, by decide⟩, ?_⟩
  show ∀ v : Fin 2, {u : Fin 2 | (RegisterSufficiency.Graph
      (FeasibleRegisterAssignment.toRegisterSufficiency chain)).Adj v u}.ncard ≤ 2
  intro v
  have hsub : {u : Fin 2 | (RegisterSufficiency.Graph
      (FeasibleRegisterAssignment.toRegisterSufficiency chain)).Adj v u} ⊆ ({0} : Set (Fin 2)) :=
    fun u hu => Set.mem_singleton_iff.mpr (Fin.ext (by simpa using (arc hu).2))
  exact (Set.ncard_le_ncard hsub).trans (by simp)

/-- The verifier admits a short certificate for the chain, and rejects a truncated bitstring. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), Cslib.Complexity.IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode chain).length ∧ R (bitEncode chain, w)) ∧
    (¬ ∃ w, w.length ≤ p.eval 1 ∧ R ([true], w)) := by
  have feasible : FeasibleRegisterAssignment.FeasibleRegisterAssignmentFeasible chain := by
    refine ⟨Equiv.refl _, (![∅, {0}, {1}] : Fin 3 → Finset (Fin 2)), ?_⟩
    dsimp only [FeasibleRegisterAssignment.toRegisterSufficiency, RegisterSufficiency.Graph]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide
  have hbad : bitDecode (α := FeasibleRegisterAssignment.FeasibleRegisterAssignmentInstance)
      [true] = none := rfl
  obtain ⟨p, R, hp, hR⟩ := feasibleRegisterAssignmentOutDegreeAtMostTwo_mem_NP
  refine ⟨p, R, hp, (hR (bitEncode chain)).mp ?_, ?_⟩
  · simp [feasibleRegisterAssignmentOutDegreeAtMostTwoDec, bitDecode_bitEncode,
      chain_wellFormed, feasible]
  · simpa [feasibleRegisterAssignmentOutDegreeAtMostTwoDec, hbad] using (hR [true]).symm

end MetaMathlibExt.Complexity.NPComplete.FeasibleRegisterAssignmentOutDegreeAtMostTwo
