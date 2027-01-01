/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.FunctorMix

/-!
# Tests for functors interpolating between the ends of a natural transformation

The interpolation is the source of the transformation if the index is zero everywhere and the target
if it is one everywhere. On a morphism from an object of index zero to an object of index one, it is
the diagonal of the naturality square.
-/

open CategoryTheory FunctorMix

variable {𝓙 𝓔 : Type*} [Category 𝓙] [Category 𝓔] {G₀ G₁ : 𝓙 ⥤ 𝓔} (α : G₀ ⟶ G₁)

example : mix α (fun _ => 0) (fun _ => le_rfl) = G₀ := rfl

example : mix α (fun _ => 1) (fun _ => le_rfl) = G₁ := rfl

/-- The transformation factors through the interpolation. -/
example (χ : 𝓙 → Fin 2) (hχ : ∀ {i j}, (i ⟶ j) → χ i ≤ χ j) :
    fromSource α χ hχ ≫ toTarget α χ hχ = α :=
  fromSource_toTarget α χ hχ

/-- On a morphism from an object of index zero to an object of index one, the interpolation is the
diagonal of the naturality square, up to the identifications of its values with those of the source
and the target of the transformation. -/
example (χ : 𝓙 → Fin 2) (hχ : ∀ {i j}, (i ⟶ j) → χ i ≤ χ j) {i j : 𝓙} (f : i ⟶ j)
    (hi : χ i = 0) (hj : χ j = 1) (ei : (mix α χ hχ).obj i = G₀.obj i)
    (ej : (mix α χ hχ).obj j = G₁.obj j) :
    (mix α χ hχ).map f ≫ eqToHom ej = eqToHom ei ≫ α.app i ≫ G₁.map f := by
  rw [← toTarget_app_one α χ hχ hj, (toTarget α χ hχ).naturality, toTarget_app_zero α χ hχ hi ei,
    Category.assoc]
