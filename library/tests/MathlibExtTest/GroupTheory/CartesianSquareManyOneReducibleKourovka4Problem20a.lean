/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CartesianSquareManyOneReducibleKourovka4Problem20a

open MathlibExt.GroupTheory.CartesianSquareManyOneReducibleKourovka4Problem20aWanted

-- The frozen refutation.
example : ¬ cartesianSquareManyOneReducible := cartesianSquareManyOneReducible_refuted

-- Some free group has a normal subgroup whose Cartesian square is not m-reducible to it.
example : ∃ (α : Type) (_ : Primcodable α) (N : Subgroup (FreeGroup α)), N.Normal ∧
    ¬ ManyOneReducible
      (fun w : List (α × Bool) × List (α × Bool) => FreeGroup.mk w.1 ∈ N ∧ FreeGroup.mk w.2 ∈ N)
      (fun w : List (α × Bool) => FreeGroup.mk w ∈ N) := by
  by_contra h
  apply cartesianSquareManyOneReducible_refuted
  intro α _ N hN
  by_contra hred
  exact h ⟨α, inferInstance, N, hN, hred⟩

-- The failure needs a special subgroup: for the whole free group a constant map is a reduction.
example : ManyOneReducible
    (fun w : List (ℕ × Bool) × List (ℕ × Bool) =>
      FreeGroup.mk w.1 ∈ (⊤ : Subgroup (FreeGroup ℕ)) ∧
        FreeGroup.mk w.2 ∈ (⊤ : Subgroup (FreeGroup ℕ)))
    (fun w : List (ℕ × Bool) => FreeGroup.mk w ∈ (⊤ : Subgroup (FreeGroup ℕ))) :=
  ⟨fun _ => [], Computable.const _, fun _ => by simp⟩
