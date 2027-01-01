/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.Comparison

@[expose] public section

open CategoryTheory

universe w u

namespace MixedComplex.GenericMixedCyclicMap

variable {A : Type u} [Category.{w} A] [Abelian A]
variable {M₀ M₁ M₂ : MixedComplex A}
variable {D₀ : GenericMixedCyclicData M₀}
variable {D₁ : GenericMixedCyclicData M₁}
variable {D₂ : GenericMixedCyclicData M₂}
variable {f : M₀ ⟶ M₁} {g : M₁ ⟶ M₂}

example (F : GenericMixedCyclicMap D₀ D₁ f)
    (G : GenericMixedCyclicMap D₁ D₂ g) (n : ℕ) :
    (comp F G).hcMap n = F.hcMap n ≫ G.hcMap n := by
  simp

example (F : GenericMixedCyclicMap D₀ D₁ f)
    (G : GenericMixedCyclicMap D₁ D₂ g) :
    (comp F G).toSBIHom = F.toSBIHom ≫ G.toSBIHom := by
  simp

example (F : GenericMixedCyclicMap D₀ D₁ f)
    [IsIso (F.hMap 0)] [IsIso (F.hMap 1)] [IsIso (F.hMap 2)] :
    IsIso (F.hcMap 2) := by
  apply F.isIso_hcMap_of_isIso_homologyMap_le 2
  intro m hm
  have hm' : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hm' with rfl | rfl | rfl
  · change IsIso (F.hMap 0)
    infer_instance
  · change IsIso (F.hMap 1)
    infer_instance
  · change IsIso (F.hMap 2)
    infer_instance

example (F : GenericMixedCyclicMap D₀ D₁ f) [QuasiIso f.underlying] :
    QuasiIso F.shortMap.τ₂ :=
  F.quasiIso_shortMap_τ₂

example (F : GenericMixedCyclicMap D₀ D₁ f) [QuasiIso f.underlying]
    (n : ℕ) : IsIso (F.hcMap n) :=
  F.isIso_hcMap n

#print axioms isIso_hcMap_of_isIso_homologyMap_le
#print axioms quasiIso_shortMap_τ₂

end MixedComplex.GenericMixedCyclicMap
