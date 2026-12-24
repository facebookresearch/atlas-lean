/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Foundations.Semantics.EventStructure
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Sum.Order

/-!
# Tests for event structures
-/

namespace Cslib

-- The event set can be infinite when each event has a finite causal past.
example : IsEventStructure (fun _ _ : ℕ => False) :=
  ⟨Set.finite_Iic, ⟨fun _ _ h => h⟩, ⟨fun _ h => h⟩, fun _ _ _ h _ => h⟩

-- Reversing the order makes the entire infinite chain the past of its top event.
example : ¬IsEventStructure (fun _ _ : ℕᵒᵈ => False) := by
  intro h
  have htop := h.1 ⊤
  rw [Set.Iic_top] at htop
  exact Set.infinite_univ (α := ℕ) htop

-- Two chains whose events conflict precisely across the chains.
example : IsEventStructure (fun x y : Bool ⊕ Bool => x.isLeft ≠ y.isLeft) := by
  refine ⟨fun _ => Set.toFinite _, ⟨fun _ _ h => h.symm⟩, ⟨fun _ h => h rfl⟩, ?_⟩
  intro e f g h hfg
  cases hfg <;> exact h

-- Declaring distinct comparable events to be in conflict breaks propagation.
example : ¬IsEventStructure (fun x y : ℕ => x ≠ y) := by
  intro h
  exact h.2.2.2 (show (1 : ℕ) ≠ 0 by decide) (Nat.zero_le 1) rfl

end Cslib
