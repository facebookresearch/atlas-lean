/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.Dimension

/-! # Tests for order dimension -/

open FinPoset FinPoset.StandardExample
open MathlibExt.Combinatorics.Order.DilworthWanted

-- Empty intersections are allowed, but do not realize a two-element chain.
example : IsRealizer (Fin.elim0 : Fin 0 → LinearOrder (Fin 1)) := by
  intro x y
  exact ⟨fun _ i => i.elim0, fun _ => le_of_eq (Subsingleton.elim x y)⟩

example : ¬ IsRealizer (Fin.elim0 : Fin 0 → LinearOrder (Fin 2)) := by
  intro h
  exact (show ¬ (1 : Fin 2) ≤ 0 by decide) ((h 1 0).mpr fun i => i.elim0)

example : IsRealizer (fun _ : Fin 1 => (inferInstance : LinearOrder (Fin 2))) :=
  fun _ _ => ⟨fun h _ => h, fun h => h 0⟩

open MathlibExt.GroupTheory.ChernikovSubgroupLatticeDimensionKourovka11Problem116Wanted in
example : HasFiniteOrderDimension (Fin 3) := by
  refine (hasFiniteOrderDimension_iff _).mpr ⟨1, fun _ => inferInstance, ?_⟩
  exact fun _ _ => ⟨fun h _ => h, fun h => h 0⟩

example : orderDimension (Fin 0) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (orderDimension_le_width _).trans
  simp [maxAntichainSize]

example : a (0 : Fin 2) ≤ b 1 := show (0 : Fin 2) ≠ 1 by decide

example : ¬ a (0 : Fin 2) ≤ b 0 := fun h => h rfl

example : ¬ b (1 : Fin 2) ≤ a 0 := fun h => h

example : ¬ a (0 : Fin 2) ≤ a 1 := show (0 : Fin 2) ≠ 1 by decide

example : ¬ b (0 : Fin 2) ≤ b 1 := show (0 : Fin 2) ≠ 1 by decide

example : orderDimension (StandardExample 2) = 2 := orderDimension_standardExample le_rfl

example : 4 ≤ maxAntichainSize (StandardExample 4) := by
  simpa only [orderDimension_standardExample (by decide : 2 ≤ 4)] using
    orderDimension_le_width (StandardExample 4)

example : orderDimension (Set (Fin 2)) = 2 := by simp [orderDimension_set]

example : orderDimension (Set (Fin 0)) = 0 := by simp [orderDimension_set]
