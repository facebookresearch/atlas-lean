/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Marks

/-! A change at one dart and a cut of two cancelling turns. -/

open Equiv Equiv.Perm MathlibExt.GroupTheory.PeriodicStabilizer

variable {G : Type} [Group G] (g : G) (hg : g ≠ 1)

include hg in
example : marked (swap false true) (fun i => if i then 1 else g) false := by
  have hb : Balanced (swap false true) (fun _ => (1 : G)) false :=
    ⟨fun _ => 1, fun _ _ => mul_one _⟩
  apply hb.change hg.symm
  rintro (_ | _) _ h
  · exact (h rfl).elim
  rfl

include hg in
example :
    Balanced (swap false true) (fun i => if i then g⁻¹ else g) false ∧
      marked (1 : Perm Bool) (fun i => if i then g⁻¹ else g) false ∧
      marked (1 : Perm Bool) (fun i => if i then g⁻¹ else g) true := by
  refine ⟨⟨fun i => if i then g else 1, ?_⟩, ?_, ?_⟩
  · rintro (_ | _) _ <;> simp
  · exact fun h => hg
      ((balanced_fixed (w := fun i : Bool => if i then g⁻¹ else g) (V := 1) rfl).mp h)
  · exact fun h => hg (inv_eq_one.mp
      ((balanced_fixed (w := fun i : Bool => if i then g⁻¹ else g) (V := 1) rfl).mp h))
