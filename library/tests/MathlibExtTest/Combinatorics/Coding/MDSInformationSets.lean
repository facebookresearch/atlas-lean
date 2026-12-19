/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.MDSInformationSets

open MathlibExt.Combinatorics.Coding

-- The two copies of a bit give an MDS code of length two; either coordinate recovers the bit.
private def C : Finset (Fin 2 → Bool) := {fun _ ↦ false, fun _ ↦ true}

example (i : Fin 2) : Function.Bijective (fun (x : C) (j : ({i} : Finset (Fin 2))) ↦ x.val j) := by
  apply mds_bijective_restrict (k := 1) C (by decide) _ _ (by simp)
  let a : C := ⟨fun _ ↦ false, by simp [C]⟩
  let b : C := ⟨fun _ ↦ true, by simp [C]⟩
  refine ⟨⟨a, b, by decide +revert, by decide +revert⟩, ?_⟩
  rintro _ ⟨x, y, hne, rfl⟩
  exact (by decide +kernel : ∀ u v : C, u ≠ v → 2 ≤ hammingDist u.val v.val) x y hne
