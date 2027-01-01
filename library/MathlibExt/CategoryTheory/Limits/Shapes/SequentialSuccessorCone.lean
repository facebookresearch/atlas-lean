/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Limits.Final

/-!
# The original limit cone after the natural successor cutoff

The opposite of `n ↦ n + 1` is initial, so whiskering retains an original
limiting cone and its point.
The projection and bonding readers retain the actual successor indices.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits

local notation "σ" =>
  (CategoryTheory.Functor.op (Monotone.functor
    ((fun _ _ h => Nat.add_le_add_right h 1) : Monotone (fun n : ℕ => n + 1))) : ℕᵒᵖ ⥤ ℕᵒᵖ)

/-- The actual native natural-successor functor on the opposite index is initial. -/
theorem natAddOneOp_initial : Functor.Initial σ := by
  let hf : Monotone (fun n : ℕ => n + 1) := fun _ _ h => Nat.add_le_add_right h 1
  letI : hf.functor.Final := (Monotone.final_functor_iff hf).2
    (fun n => ⟨n, Nat.le_succ n⟩)
  exact Functor.initial_op_of_final hf.functor

/-- Native initial whiskering retains the original cone point and limit data. -/
def isLimitNatAddOneWhisker {D : Type u} [Category.{v} D]
    {T : ℕᵒᵖ ⥤ D} (s : Cone T) (hs : IsLimit s) : IsLimit (s.whisker σ) :=
  letI : Functor.Initial σ := natAddOneOp_initial
  (Functor.Initial.isLimitWhiskerEquiv σ s).symm hs

/-- The reindexed original cone leg is precisely its successor leg. -/
@[simp]
theorem natAddOneWhisker_π_app {D : Type u} [Category.{v} D]
    {T : ℕᵒᵖ ⥤ D} (s : Cone T) (N : ℕ) :
    (s.whisker σ).π.app (op N) = s.π.app (op (N + 1)) := rfl

/-- The actual successor bonding map is the original next bonding map. -/
@[simp]
theorem natAddOneWhisker_map_succ {D : Type u} [Category.{v} D]
    (T : ℕᵒᵖ ⥤ D) (N : ℕ) :
    (σ ⋙ T).map (homOfLE (Nat.le_succ N)).op =
      T.map (homOfLE (Nat.le_succ (N + 1))).op := rfl

end CategoryTheory.Limits
