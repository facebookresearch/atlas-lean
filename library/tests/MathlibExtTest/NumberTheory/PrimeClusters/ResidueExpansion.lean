/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClusters.ResidueExpansion

open MathlibExt.NumberTheory.PrimeClusters Finset

-- A representative at the joint modulus has the original class and the requested shift.
example : adjoinShift (show Nat.Coprime 4 3 by decide) 1 2 = (1 : ℕ) := by
  rw [adjoinShift_eq]
  decide

-- Excluding the chosen slot makes the model mass zero on a class hitting that slot.
example (X : ℝ) :
    unitMain X 2 12 (adjoinShift (show Nat.Coprime 4 3 by decide) 1 2) = 0 := by
  have h := respectsSlots_unit {3} (fun _ : Unit ↦ 2) X ()
    (by simp; exact ⟨by decide, Function.injective_of_subsingleton _⟩)
  simpa using h 3 (mem_singleton_self _) 4 (by decide) (by decide) 1 ()

-- Empty products retain just the error at the original modulus.
example (C : ℝ) (δ : ℕ → ℝ) : expansionBound ∅ 5 C δ = δ 5 := by
  simp [expansionBound]
