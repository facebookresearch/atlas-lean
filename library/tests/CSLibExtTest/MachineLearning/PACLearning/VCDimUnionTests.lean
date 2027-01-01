/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PACLearning.VCDimUnion

/-! # Tests for `CSLibExt.MachineLearning.PACLearning.VCDimUnion` -/

namespace CSLibExtTest.MachineLearning.PACLearning.VCDimUnion

open Cslib.MachineLearning.PACLearning

variable {α : Type*}

-- The class of the constant classifier `false`, and that of the constant classifier `true`.
private abbrev allFalse : ConceptClass α Bool := {fun _ => false}
private abbrev allTrue : ConceptClass α Bool := {fun _ => true}

-- Each constant class shatters only the empty set.
private theorem card_eq_zero_of_setShatters_allFalse {W : Finset α}
    (hW : SetShatters (allFalse : ConceptClass α Bool) ↑W) : W.card = 0 := by
  rw [Finset.card_eq_zero, ← Finset.coe_eq_empty]
  obtain ⟨c, hc, hcW⟩ := hW ↑W le_rfl
  rw [Set.mem_singleton_iff.1 hc] at hcW
  rw [← hcW]
  ext x
  simp

private theorem card_eq_zero_of_setShatters_allTrue {W : Finset α}
    (hW : SetShatters (allTrue : ConceptClass α Bool) ↑W) : W.card = 0 := by
  rw [Finset.card_eq_zero, ← Finset.coe_eq_empty]
  obtain ⟨c, hc, hcW⟩ := hW ∅ (Set.empty_subset _)
  rw [Set.mem_singleton_iff.1 hc] at hcW
  simpa using hcW

private theorem vcDim_allFalse : vcDim (allFalse : ConceptClass α Bool) = 0 :=
  Nat.eq_zero_of_le_zero (csSup_le' fun _ ⟨_, hWn, hW⟩ =>
    hWn ▸ (card_eq_zero_of_setShatters_allFalse hW).le)

private theorem vcDim_allTrue : vcDim (allTrue : ConceptClass α Bool) = 0 :=
  Nat.eq_zero_of_le_zero (csSup_le' fun _ ⟨_, hWn, hW⟩ =>
    hWn ▸ (card_eq_zero_of_setShatters_allTrue hW).le)

-- Test section: the two constant classes have finite VC dimension, so their union does too.
example : HasFiniteVCDim ((allFalse : ConceptClass α Bool) ∪ allTrue) :=
  (vcDim_union_le allFalse allTrue).1.2
    ⟨hasFiniteVCDim_iff.2 ⟨0, fun _ hW => (card_eq_zero_of_setShatters_allFalse hW).le⟩,
      hasFiniteVCDim_iff.2 ⟨0, fun _ hW => (card_eq_zero_of_setShatters_allTrue hW).le⟩⟩

-- Test section: the bound is attained with `VC(C₁) = VC(C₂) = 0`. On a nonempty domain the union of
-- the two constant classes shatters every single point, so its VC dimension is `1 = 0 + 0 + 1`.
example (a : α) :
    vcDim ((allFalse : ConceptClass α Bool) ∪ allTrue) =
      vcDim (allFalse : ConceptClass α Bool) + vcDim (allTrue : ConceptClass α Bool) + 1 := by
  classical
  have hfin : HasFiniteVCDim ((allFalse : ConceptClass α Bool) ∪ allTrue) :=
    (vcDim_union_le allFalse allTrue).1.2
      ⟨hasFiniteVCDim_iff.2 ⟨0, fun _ hW => (card_eq_zero_of_setShatters_allFalse hW).le⟩,
        hasFiniteVCDim_iff.2 ⟨0, fun _ hW => (card_eq_zero_of_setShatters_allTrue hW).le⟩⟩
  have hshat : SetShatters ((allFalse : ConceptClass α Bool) ∪ allTrue) ↑({a} : Finset α) := by
    intro W' hW'
    rw [Finset.coe_singleton] at hW'
    rcases Set.subset_singleton_iff_eq.1 hW' with h | h
    · exact ⟨fun _ => false, Or.inl rfl, by simp [h]⟩
    · exact ⟨fun _ => true, Or.inr rfl, by simp [h]⟩
  have hge : 1 ≤ vcDim ((allFalse : ConceptClass α Bool) ∪ allTrue) :=
    le_csSup hfin ⟨{a}, Finset.card_singleton a, hshat⟩
  have hle := (vcDim_union_le (allFalse : ConceptClass α Bool) allTrue).2
  rw [vcDim_allFalse, vcDim_allTrue] at hle ⊢
  omega

end CSLibExtTest.MachineLearning.PACLearning.VCDimUnion
