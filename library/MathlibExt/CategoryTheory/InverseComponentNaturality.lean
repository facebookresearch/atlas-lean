/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Iso

/-! Naturality of the inverse components of a commuting square. -/

@[expose] public section
open CategoryTheory
namespace CategoryTheory

/-- If `a ≫ hB = hA ≫ b`, where `kA` is inverse to `hA` and `kB` is a retraction of `hB`, then `b
≫ kB = kA ≫ a`. -/
theorem inverse_component_naturality {C : Type*} [Category C]
    {A B D E : C} (a : A ⟶ B) (b : D ⟶ E)
    (hA : A ⟶ D) (kA : D ⟶ A) (hB : B ⟶ E) (kB : E ⟶ B)
    (h1 : hA ≫ kA = 𝟙 A) (h2 : kA ≫ hA = 𝟙 D)
    (h3 : hB ≫ kB = 𝟙 B) (hn : a ≫ hB = hA ≫ b) :
    b ≫ kB = kA ≫ a := by
  have : IsIso hA := ⟨⟨kA,h1,h2⟩⟩
  apply (cancel_epi hA).mp
  calc
    _ = (hA ≫ b) ≫ kB := (Category.assoc _ _ _).symm
    _ = (a ≫ hB) ≫ kB := congrArg (fun x => x ≫ kB) hn.symm
    _ = a := (Category.assoc _ _ _).trans ((congrArg (fun x => a ≫ x) h3).trans (Category.comp_id _))
    _ = _ := ((Category.assoc hA kA a).symm.trans
      ((congrArg (fun x => x ≫ a) h1).trans (Category.id_comp _))).symm

end CategoryTheory
