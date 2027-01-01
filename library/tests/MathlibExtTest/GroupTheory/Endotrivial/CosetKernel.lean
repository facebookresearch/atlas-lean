/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Endotrivial.CosetKernel

-- Every entry for constant weights is one, including entries on free pairs.
example {G k : Type} [Group G] [Field k] [Finite G] {S : Subgroup G} (hs : S ≠ ⊥) :
    ∃ W : Matrix (G ⧸ S) (G ⧸ S) k, Endotrivial.Invariant G W ∧ ∀ i j, W i j = 1 := by
  obtain ⟨W, hi, _, hr, _⟩ := Endotrivial.coset_weights (w := fun _ => (1 : kˣ)) hs
    (fun _ _ _ _ _ _ _ => (one_mul _).symm) (fun _ _ => rfl)
  refine ⟨W, hi, fun i j => ?_⟩
  obtain ⟨_, h⟩ := hr i j
  exact h
