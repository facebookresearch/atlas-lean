/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Counting

/-!
# A transitive action with a one-point base
-/

open DistinguishingSet MulAction Equiv Finset

example {Y : Type} [Fintype Y] [DecidableEq Y] {P : Subgroup (Perm Y)}
    [IsPretransitive P Y] (hn : Fintype.card Y = 512)
    (hf : ∀ x : Y, fixingSubgroup P {x} = ⊥) :
    ∃ A : Fin (Fintype.card Y + 1) → Set Y,
      ∀ i j (g : P), g.val '' A i = A j → i = j ∧ g = 1 := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Y by omega)
  apply many_regular (l := 10) (B := {x}) (by decide) (by omega) (by omega)
    (by simpa using hf x) (by rw [card_singleton]; omega)
  intro g hg
  have hs : g.val.support = univ := by
    ext y
    simp only [Perm.mem_support, mem_univ, iff_true]
    intro he
    have hm : g ∈ fixingSubgroup P {y} := by
      rw [mem_fixingSubgroup_iff]
      rintro _ rfl
      exact he
    rw [hf, Subgroup.mem_bot] at hm
    exact hg hm
  rw [hs, card_univ]
  omega
