/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Int.Order.Basic
import MathlibExt.Order.VonNeumannFrame

/-!
# Tests for von Neumann frames
-/

-- Repeated entries are allowed, even in a lattice without a least element.
example : VonNeumannFrame ℤ 2 where
  two_le := le_rfl
  aBot := 1
  a₁ := 1
  a := fun _ => 1
  c := fun _ => 1
  inf_prefix_eq j := by
    rw [Fin.eq_zero j, show Finset.Iio (0 : Fin 1) = ∅ by decide, Finset.fold_empty]
    rfl
  inf_first_c_eq _ := rfl
  inf_a_c_eq _ := rfl
  sup_first_c_eq _ := rfl
  sup_a_c_eq _ := rfl

example : IsEmpty (VonNeumannFrame ℤ 1) := ⟨fun f => (by decide : ¬ 2 ≤ 1) f.two_le⟩

-- At $j=3$ the join uses exactly the first two axes, regardless of the fourth.
example {L : Type*} [Lattice L] [IsModularLattice L] (f : VonNeumannFrame L 4) :
    f.a 1 ⊓ (f.a₁ ⊔ f.a 0) = f.aBot := by
  simpa [show Finset.Iio (1 : Fin 3) = {0} by decide, sup_comm] using f.inf_prefix_eq 1
