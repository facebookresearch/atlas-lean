/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CountableFamilyGeneratingVarietiesKourovka4Problem47

namespace MathlibExt.GroupTheory

example : ¬ CountableFamilyGeneratingVarietiesKourovka4Problem47Wanted.existsCountableFamilyGeneratingAllVarieties :=
  CountableFamilyGeneratingVarietiesKourovka4Problem47Wanted.existsCountableFamilyGeneratingAllVarieties_refuted

namespace FormationVarietyPGroupsKourovka11Problem21Wanted

example (G : ℕ → Type) [∀ i, Group (G i)] :
    ¬ ∀ L : Set (FreeGroup ℕ), ∃ S : Set ℕ, ∀ (H : Type) [Group H],
      SatisfiesLaws L H ↔ SatisfiesLaws {w | ∀ i ∈ S, SatisfiesLaws {w} (G i)} H :=
  fun h => CountableFamilyGeneratingVarietiesKourovka4Problem47Wanted.existsCountableFamilyGeneratingAllVarieties_refuted
    ⟨G, inferInstance, h⟩

example : ¬ SatisfiesLaws {w | ∀ i ∈ (∅ : Set ℕ),
    SatisfiesLaws {w} (GroupLawSeparation.Witness (fun _ => 1))}
    (GroupLawSeparation.Witness (fun _ => 1)) := by
  obtain ⟨φ, hφ⟩ := GroupLawSeparation.W_not_law (b := fun _ => 1) rfl
  exact fun h => hφ (h _ (fun _ hi => False.elim hi) φ)

end FormationVarietyPGroupsKourovka11Problem21Wanted

end MathlibExt.GroupTheory
