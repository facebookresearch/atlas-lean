/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Category.ModuleCat.QuotientBasis

/-!
# Basis criterion with the same quotient twice

Check the unit scalar case of the basis criterion and the special
case where the ideal in the quotient is zero.
-/

open CategoryTheory ModuleCat

universe u

variable {A D : Type u} [CommRing A] [CommRing D] (p : A →+* D)
  (hp : Function.Surjective p) (N : ModuleCat.{u} D)

include hp in
example {ι : Type*} (M : ModuleCat.{u} A) (g : M ⟶ (restrictScalars p).obj N)
    (b : Module.Basis ι A M) (c : Module.Basis ι D N) (h : ∀ i, g (b i) = c i) :
    IsIso ((extendScalars p).map g) :=
  isIso_extendScalars_map_of_basis p p hp hp le_rfl g b c 1 isUnit_one (by simpa using h)

include hp in
example (x : (restrictScalars p).obj N) :
    x ∈ Ideal.comap p ⊥ • (⊤ : Submodule A ((restrictScalars p).obj N)) ↔ x = 0 := by
  rw [mem_smul_top_restrictScalars p hp N, Submodule.bot_smul, Submodule.mem_bot]
  rfl
