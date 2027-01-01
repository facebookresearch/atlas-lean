/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Endotrivial.FiniteMatrices

-- Nonzero entries on a singleton index set are preserved by multiplication.
example {H k : Type} [Group H] [Finite H] [Field k] {p : ℕ} [Fact p.Prime]
    [CharP k p] (χ : H →* kˣ) (a : H) :
    ∃ B : Matrix Unit Unit k, B () () ≠ 0 ∧ B * B = B := by
  refine Endotrivial.character_idempotent χ 1 (fun B => B () () ≠ 0) ?_
    (Matrix.of fun _ _ => (χ a : k)) (χ a).ne_zero (fun _ _ => ⟨a, by simp⟩)
  intro A B hA hB
  simpa [Matrix.mul_apply] using mul_ne_zero hA hB
