/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SolubleVarietyNotFinitelyGeneratedKourovka5Problem43
import Mathlib.Tactic.Push

namespace MathlibExt.GroupTheory

open SolubleVarietyNotFinitelyGeneratedKourovka5Problem43Wanted
open FormationVarietyPGroupsKourovka11Problem21Wanted (SatisfiesLaws)
open GroupLawsShared (LawConsequence)

example : existsSolubleVarietyNotGeneratedByFinite :=
  existsSolubleVarietyNotGeneratedByFinite_holds

-- A countermodel to the common law is infinite but still satisfies the derived bound.
example : ∃ (L : Set (FreeGroup ℕ)) (w : FreeGroup ℕ) (d : ℕ),
    (∀ (H : Type) [Group H], SatisfiesLaws L H → Subgroup.derivedSeries H d = ⊥) ∧
    (∀ (H : Type) [Group H] [Finite H], SatisfiesLaws L H → SatisfiesLaws {w} H) ∧
    ∃ (G : Type) (_ : Group G), ¬ Finite G ∧ SatisfiesLaws L G ∧
      Subgroup.derivedSeries G d = ⊥ ∧ ¬ SatisfiesLaws {w} G := by
  obtain ⟨L, ⟨d, hd⟩, w, hfin, h⟩ := existsSolubleVarietyNotGeneratedByFinite_holds
  unfold LawConsequence at h
  push Not at h
  obtain ⟨G, inst, hG, hw⟩ := h
  exact ⟨L, w, d, hd, hfin, G, inst, fun _ => hw (hfin G hG), hG, hd G hG, hw⟩

end MathlibExt.GroupTheory
