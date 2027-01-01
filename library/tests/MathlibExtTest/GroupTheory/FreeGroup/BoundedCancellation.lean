/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.BoundedCancellation

/-!
# Bounded cancellation needs an injective homomorphism
-/

open FreeGroup

-- The identity satisfies the bound.
example {α : Type*} [Fintype α] [DecidableEq α] (u v : FreeGroup α)
    (h : norm (u * v) = norm u + norm v) :
    norm u + norm v ≤ norm (u * v) + 2 * ∑ i : α, norm (of i) :=
  norm_add_norm_le_of_injective (MonoidHom.id _) Function.injective_id h

-- Sending two generators to `x` and `x⁻¹` cancels an unbounded amount.
example : ∃ (φ : FreeGroup Bool →* FreeGroup Unit) (u v : FreeGroup Bool),
    norm (u * v) = norm u + norm v ∧
      norm (φ (u * v)) + 2 * ∑ i, norm (φ (of i)) < norm (φ u) + norm (φ v) :=
  ⟨lift fun b => if b then of () else (of ())⁻¹, of true ^ 3, of false ^ 3, by decide, by decide⟩
