/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.RingTheory.Ideal.Basic

/-!
# Injectivity of vector-space objects

Every module over a division ring satisfies Baer's criterion: an ideal is
zero or the whole ring. This supplies injective coefficient objects for
the cofree resolution of nonnegative complexes of vector spaces.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v

namespace ModuleCat

variable (R : Type u) [DivisionRing R]

/-- Every vector-space object is injective. -/
instance injective_of_divisionRing (V : ModuleCat.{v} R) : CategoryTheory.Injective V := by
  letI : Module.Injective R V := Module.Baer.injective (fun I g => by
    rcases I.eq_bot_or_top with rfl | rfl
    · refine ⟨0, ?_⟩
      intro x hx
      have hx0 : x = 0 := by simpa only [Ideal.mem_bot] using hx
      subst x
      exact (show g (0 : ↥(⊥ : Ideal R)) = 0 from map_zero g).symm
    · let toTop : R →ₗ[R] (⊤ : Ideal R) :=
        { toFun x := ⟨x, by simp⟩
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      refine ⟨g.comp toTop, ?_⟩
      intro x hx
      apply congrArg g
      exact Subtype.ext rfl)
  change CategoryTheory.Injective (ModuleCat.of R V)
  exact Module.injective_object_of_injective_module R V

end ModuleCat
