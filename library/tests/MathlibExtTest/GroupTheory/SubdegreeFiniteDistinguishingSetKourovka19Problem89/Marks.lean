/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Marks

/-!
# Marks in regular actions
-/

open DistinguishingSet MulAction
open scoped Pointwise

example (G : Type) [CommGroup G] : ∃ M : Set G, stabilizer G M = ⊥ :=
  abelian_marks G G inferInstance

example (G : Type) [Group G] [Finite G] [IsSimpleGroup G] (h : commutator G = ⊤) :
    ∃ M : Set G, stabilizer G M ≠ ⊤ := by
  let p : SimpleProjection G := ⟨G, h, .id G, Function.surjective_id⟩
  have hd : DetectsDerived (Nat.card G) G := fun _ _ he => he p le_rfl
  obtain ⟨M, hm⟩ := hd.marks G
  refine ⟨M, fun he => hm p rfl ?_⟩
  rw [he, Subgroup.map_top, p.proj.range_eq_top_of_surjective p.onto]
