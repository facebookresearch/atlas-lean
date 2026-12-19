/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.StorageTimeSequencingSatDecPolyManyOneRedStorageTimeSequencing
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

namespace MetaMathlibExt.Complexity.NPComplete.StorageTimeSequencing

open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)
open MetaMathlibExt.ComplexityTheory (IsPolyTime NP DecisionProblem)

/-- The theorem gives a polynomial-time map that sends satisfiable formula codes to accepted
storage-time instances, and unsatisfiable or malformed codes to rejected bit strings. -/
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ∀ x, Cslib.CookLevin.satDec x = true ↔ storageTimeSequencingDec (f x) = true := by
  obtain ⟨f, hf, hx⟩ := satDec_polyManyOneRed_storageTimeSequencing
  exact ⟨f, hf, fun x => by rw [hx x]⟩

/-- Rejection is preserved as well: a rejected formula code maps to a rejected instance. -/
example (x : List Bool) (hx : Cslib.CookLevin.satDec x = false) :
    ∃ f : List Bool → List Bool, IsPolyTime f ∧ storageTimeSequencingDec (f x) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_storageTimeSequencing
  exact ⟨f, hf, (he x).symm.trans hx⟩

/-- Composed with the Cook–Levin reduction, STORAGE-TIME SEQUENCING is NP-hard. -/
example (L : DecisionProblem) (hL : L ∈ NP) :
    Cslib.Complexity.PolyManyOneRed L storageTimeSequencingDec := by
  obtain ⟨g, hg, eg⟩ := Cslib.Complexity.CookLevin.Hardness.satDec_npHard L hL
  obtain ⟨f, hf, ef⟩ := satDec_polyManyOneRed_storageTimeSequencing
  exact ⟨f ∘ g, hg.comp hf, fun x => (eg x).trans (ef (g x))⟩

/-- A storage-time instance on the target side: two unit tasks with the arc `0 → 1`, bound `2`,
is accepted, so the target language is not empty. -/
example : storageTimeSequencingDec (bitEncode (([1, 1], [(0, 1, 1)], 2) :
    StorageTimeSequencingInstance)) = true := by
  have hwf : WellFormed (([1, 1], [(0, 1, 1)], 2) : StorageTimeSequencingInstance) := by
    refine ⟨by decide, by decide, by decide, fun v h => ?_, by decide⟩
    have step : ∀ u w, (Graph (([1, 1], [(0, 1, 1)], 2) : StorageTimeSequencingInstance)).Adj u w →
        (u : ℕ) = 0 ∧ (w : ℕ) = 1 := by
      rintro u w ⟨e, he, h1, h2⟩
      simp only [List.mem_singleton] at he
      subst he
      exact ⟨h1.symm, h2.symm⟩
    have path : ∀ u w, Relation.TransGen
        (Graph (([1, 1], [(0, 1, 1)], 2) : StorageTimeSequencingInstance)).Adj u w →
        (u : ℕ) = 0 ∧ (w : ℕ) = 1 := by
      intro u w huw
      induction huw with
      | single h => exact step _ _ h
      | tail _ h ih => exact ⟨ih.1, (step _ _ h).2⟩
    have := path v v h
    omega
  have hf : StorageTimeSequencingFeasible (([1, 1], [(0, 1, 1)], 2) :
      StorageTimeSequencingInstance) := ⟨[0, 1], List.Perm.refl _, by decide, by decide⟩
  simp [storageTimeSequencingDec, bitDecode_bitEncode, hwf, hf]

end MetaMathlibExt.Complexity.NPComplete.StorageTimeSequencing
