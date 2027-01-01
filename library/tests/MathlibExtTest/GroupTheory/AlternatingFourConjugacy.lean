/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AlternatingFourConjugacy

/-!
# Tests for the conjugacy classes of the alternating group on four letters

The inverse of a $3$-cycle is in the other class, whereas changing the pairing of the four
letters does not change the class of a double transposition.
-/

open Equiv.Perm alternatingGroup ConjClasses

local notation "A₄" => alternatingGroup (Fin 4)

example :
    let c₁ : A₄ := ⟨c[0, 1, 2], by apply mem_alternatingGroup.mpr; decide⟩
    let c₂ : A₄ := ⟨c[0, 2, 1], by apply mem_alternatingGroup.mpr; decide⟩
    ¬ IsConj c₁ c₂ := by
  intro c₁ c₂ h
  have hdistinct := conjugacyClasses_fin_four.1.tail.tail
  exact (List.nodup_cons.mp hdistinct).1 (List.mem_singleton.mpr (mk_eq_mk_iff_isConj.mpr h))

example :
    let d : A₄ := ⟨c[0, 1] * c[2, 3], by apply mem_alternatingGroup.mpr; decide⟩
    let e : A₄ := ⟨c[0, 2] * c[1, 3], by apply mem_alternatingGroup.mpr; decide⟩
    IsConj d e := by
  intro d e
  change e ∈ (ConjClasses.mk d).carrier
  rw [conjugacyClasses_fin_four.2.2.2.2.1]
  exact Or.inr (Or.inl rfl)

example : Nat.card (ConjClasses A₄) = 4 :=
  conjugacyClasses_fin_four.2.2.1
