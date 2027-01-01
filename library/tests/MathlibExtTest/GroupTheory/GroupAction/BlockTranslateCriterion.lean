/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupAction.BlockTranslateCriterion

open scoped Pointwise

/-- The whole set is a part of an invariant partition, the trivial one. -/
example {G X : Type*} [Group G] [MulAction G X] [MulAction.IsPretransitive G X] [Nonempty X] :
    ∃ P : Set (Set X), Setoid.IsPartition P ∧ (∀ (g : G) (A : Set X), A ∈ P ↔ g • A ∈ P) ∧
      Set.univ ∈ P :=
  (MulAction.exists_invariant_partition_mem_iff Set.univ_nonempty).mpr fun g => by simp

/-- A part of an invariant partition is a block in the translate sense. -/
example {G X : Type*} [Group G] [MulAction G X] [MulAction.IsPretransitive G X] {B : Set X}
    (hB : B.Nonempty) (P : Set (Set X)) (hP : Setoid.IsPartition P)
    (hinv : ∀ (g : G) (A : Set X), A ∈ P ↔ g • A ∈ P) (hBP : B ∈ P) (g : G) :
    g • B = B ∨ Disjoint (g • B) B :=
  (MulAction.exists_invariant_partition_mem_iff hB).mp ⟨P, hP, hinv, hBP⟩ g
