/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.CochainComplex.SymbolFilteredSplittings

open CategoryTheory HomologicalComplex CochainComplex

variable {K : Type} [Field K] (A : CochainComplex (ModuleCat.{0} K) ℤ)

-- Realizing the identity on cohomology recovers the identity up to homotopy.
example : ∃ f : A ⟶ A, (∀ i, homologyMap f i = 𝟙 _) ∧ Nonempty (Homotopy f (𝟙 A)) := by
  obtain ⟨f, hf⟩ := exists_map_of_homology (A := A) (B := A) (fun _ ↦ 𝟙 _)
  exact ⟨f, hf, homotopy_of_homology_eq f _ (fun i ↦ (hf i).trans (homologyMap_id A i).symm)⟩

-- The endpoints stay fixed while an arbitrary shear is prescribed on middle cohomology.
example {S : ShortComplex (CochainComplex (ModuleCat.{0} K) ℤ)} (h : S.ShortExact)
    (l : ∀ i, S.X₃.homology i ⟶ S.X₁.homology i) :
    ∃ b : S.X₂ ≅ S.X₂, S.f ≫ b.hom = S.f ∧ b.hom ≫ S.g = S.g ∧
      ∀ i, homologyMap b.hom i = 𝟙 _ + homologyMap S.g i ≫ l i ≫ homologyMap S.f i := by
  have hz (i : ℤ) : homologyMap S.f i ≫ homologyMap S.g i = 0 := by
    rw [← homologyMap_comp, S.zero, homologyMap_zero]
  let v (i : ℤ) := 𝟙 _ + homologyMap S.g i ≫ l i ≫ homologyMap S.f i
  obtain ⟨b, hf, hg, hv⟩ := lift_homology_sequence h h (Iso.refl _) (Iso.refl _) v
    (by intro i; simp [v, Preadditive.comp_add, reassoc_of% (hz i)])
    (by intro i; simp [v, Preadditive.add_comp, hz])
    (by intro i; simp)
  exact ⟨b, by simpa using hf, by simpa using hg, hv⟩
