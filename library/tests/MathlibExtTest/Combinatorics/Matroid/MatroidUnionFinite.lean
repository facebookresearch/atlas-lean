/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Matroid.MatroidUnionFinite

/-! # Tests for `MatroidUnionFinite` -/

open Matroid

example {α ι : Type*} [Finite ι]
    (M : ι → Matroid α) {E : Set α} (hE : ∀ i, (M i).E = E) :
    ∃ N : Matroid α, N.E = E ∧ ∀ I : Set α, I.Finite →
      (N.Indep I ↔ SeparatePackingCovering.FamilyCovering I M) :=
  exists_union_on_finite_sets M hE

example (E : Set ℕ) :
    ∃ N : Matroid ℕ, N.E = E ∧ ∀ I : Set ℕ, I.Finite → (N.Indep I ↔ I = ∅) := by
  obtain ⟨N, hNE, hN⟩ := exists_union_on_finite_sets (ι := Empty)
    (fun i => i.elim) (E := E) (fun i => i.elim)
  refine ⟨N, hNE, fun I hIfin => ?_⟩
  rw [hN I hIfin, SeparatePackingCovering.familyCovering_iff]
  constructor
  · rintro ⟨K, _, rfl⟩
    simp
  · rintro rfl
    exact ⟨fun i => i.elim, fun i => i.elim, by simp⟩
