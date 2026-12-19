/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import MathlibExt.Algebra.Homology.HomotopyCategory.HomComplexCocycle

/-!
# Base actions on Hom-complex cohomology

Let C be preadditive and n an integer. A degree-n Hom-complex cohomology class between integer
cochain complexes can be precomposed with a source complex map and postcomposed with a target
complex map. The actions are defined through the homotopy-category quotient, so they depend only
on the homotopy classes of the degree-zero maps.

These actions satisfy the identity and composition laws, and independent source and target
actions commute.
-/

@[expose] public section

open CategoryTheory
universe u v

namespace CochainComplex.HomComplex.CohomologyClass

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {F G H K L : CochainComplex C ℤ} {n : ℤ}

/-- In a preadditive category, a map `f : F → G` of integer cochain complexes induces the
additive map `Hⁿ Hom(G,K) → Hⁿ Hom(F,K)` given by precomposition with `f`. -/
noncomputable def precomp (f : F ⟶ G) :
    CohomologyClass G K n →+ CohomologyClass F K n where
  toFun x := homAddEquiv.symm ((HomotopyCategory.quotient C _).map f ≫ homAddEquiv x)
  map_zero' := by simp
  map_add' x y := by simp

/-- In a preadditive category, a map `f : G → K` of integer cochain complexes induces the
additive map `Hⁿ Hom(F,G) → Hⁿ Hom(F,K)` given by postcomposition with `f`. In the homotopy
category this composes the class with the shifted map `f[n]`. -/
noncomputable def postcomp (f : G ⟶ K) :
    CohomologyClass F G n →+ CohomologyClass F K n where
  toFun x := homAddEquiv.symm
    (homAddEquiv x ≫ (HomotopyCategory.quotient C _).map
      ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) n).map f))
  map_zero' := by simp
  map_add' x y := by simp

/-- For integer cochain complexes in a preadditive category, precomposition by `f : F → G`
sends the class of a degree-`n` cocycle `z : G → K` to the class of `z.precomp f`. -/
@[simp] lemma precomp_mk (f : F ⟶ G) (z : Cocycle G K n) :
    precomp f (mk z) = mk (z.precomp f) := by
  apply homAddEquiv.injective
  simp only [precomp]
  simp [CohomologyClass.toHom_mk, Cocycle.equivHomShift_symm_precomp]

/-- For integer cochain complexes in a preadditive category, postcomposition by `f : G → K`
sends the class of a degree-`n` cocycle `z : F → G` to the class of `z.postcomp f`. -/
@[simp] lemma postcomp_mk (f : G ⟶ K) (z : Cocycle F G n) :
    postcomp f (mk z) = mk (z.postcomp f) := by
  apply homAddEquiv.injective
  simp only [postcomp]
  simp [CohomologyClass.toHom_mk, Cocycle.equivHomShift_symm_postcomp]

/-- For integer cochain complexes `F,K` in a preadditive category, precomposition by `id_F`
is the identity additive map on degree-`n` cohomology classes from `F` to `K`. -/
@[simp] lemma precomp_id :
    precomp (K := K) (n := n) (𝟙 F) = AddMonoidHom.id _ := by
  ext x
  obtain ⟨z, rfl⟩ := mk_surjective x
  simp [precomp_mk]

/-- For integer cochain complexes in a preadditive category and maps `f : F → G`, `g : G → H`,
precomposition by `f ≫ g` first applies `precomp g` and then `precomp f` to a degree-`n` class
from `H` to `K`. The additive-hom composition therefore has `precomp f` on the outside. -/
@[simp] lemma precomp_comp (f : F ⟶ G) (g : G ⟶ H) :
    precomp (K := K) (n := n) (f ≫ g) =
      (precomp (K := K) (n := n) f).comp
        (precomp (K := K) (n := n) g) := by
  ext x
  obtain ⟨z, rfl⟩ := mk_surjective x
  simp [precomp_mk]

/-- For integer cochain complexes `F,G` in a preadditive category, postcomposition by `id_G`
is the identity additive map on degree-`n` cohomology classes from `F` to `G`. -/
@[simp] lemma postcomp_id :
    postcomp (F := F) (n := n) (𝟙 G) = AddMonoidHom.id _ := by
  ext x
  obtain ⟨z, rfl⟩ := mk_surjective x
  simp [postcomp_mk]

/-- For integer cochain complexes in a preadditive category and maps `f : G → K`, `g : K → L`,
postcomposition by `f ≫ g` first applies `postcomp f` and then `postcomp g` to a degree-`n` class
from `F` to `G`. The additive-hom composition therefore has `postcomp g` on the outside. -/
@[simp] lemma postcomp_comp (f : G ⟶ K) (g : K ⟶ L) :
    postcomp (F := F) (n := n) (f ≫ g) =
      (postcomp (F := F) (n := n) g).comp
        (postcomp (F := F) (n := n) f) := by
  ext x
  obtain ⟨z, rfl⟩ := mk_surjective x
  simp [postcomp_mk]

/-- For integer cochain complexes in a preadditive category, source precomposition by
`f : F → G` commutes with target postcomposition by `g : K → L` on degree-`n` classes from
`G` to `K`. The left additive-hom composite applies postcomposition first, while the right
composite applies precomposition first. -/
lemma precomp_postcomp (f : F ⟶ G) (g : K ⟶ L) :
    (precomp (K := L) (n := n) f).comp (postcomp (F := G) (n := n) g) =
      (postcomp (F := F) (n := n) g).comp
        (precomp (K := K) (n := n) f) := by
  ext x
  obtain ⟨z, rfl⟩ := mk_surjective x
  simp [precomp_mk, postcomp_mk, Cocycle.precomp_postcomp]

end CochainComplex.HomComplex.CohomologyClass
