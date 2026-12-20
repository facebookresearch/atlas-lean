/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ConcatenatedCode

open Cslib.CodingTheory

-- Every output word, and only such a word, is obtained by encoding each outer symbol.
example {F E : Type*} [Field F] [Field E] [Algebra F E] {N n : ℕ}
    (A : LinearCode E (Fin N)) (B : LinearCode F (Fin n)) (e : E ≃ₗ[F] B)
    (w : Fin N × Fin n → F) :
    w ∈ A.concatenate e ↔ ∃ x : A, ∀ i j, (e (x.val i)).val j = w (i, j) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, fun _ _ ↦ rfl⟩
  · rintro ⟨x, h⟩
    exact ⟨x, funext fun ij ↦ h ij.1 ij.2⟩
