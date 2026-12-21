/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.SpectralObject.FirstPage

/-!
# Structural changes of first-page interval indices

Equal index endpoints induce an isomorphism of interval arrows.
The first-page presentation is compatible with this interval isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

universe u v uι uκ

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type uι} [Preorder ι] {κ : Type uκ}
  {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- The interval-arrow isomorphism induced by equalities of its endpoints. -/
def firstPageIndexArrowIso (data : SpectralSequenceDataCore ι c r₀) (pq : κ)
    (i j : ι) (hi : i = data.i₁ pq) (hj : j = data.i₂ pq) :
    mk₁ (homOfLE (data.le₁₂' pq hi hj)) ≅ mk₁ (homOfLE (data.le₁₂ pq)) :=
  isoMk₁ (eqToIso hi) (eqToIso hj) (by subsingleton)

@[simp]
theorem firstPageIndexArrowIso_refl (data : SpectralSequenceDataCore ι c r₀) (pq : κ) :
    firstPageIndexArrowIso data pq (data.i₁ pq) (data.i₂ pq) rfl rfl = Iso.refl _ := by
  apply Iso.ext
  exact Subsingleton.elim _ _

/-- The mapped interval-arrow isomorphism induced by equalities of its endpoints. -/
def firstPageMappedIndexArrowIso {D : Type*} [Category D] (F : ι ⥤ D)
    (data : SpectralSequenceDataCore ι c r₀) (pq : κ)
    (i j : ι) (hi : i = data.i₁ pq) (hj : j = data.i₂ pq) :
    mk₁ (F.map (homOfLE (data.le₁₂' pq hi hj))) ≅
      mk₁ (F.map (homOfLE (data.le₁₂ pq))) :=
  (F.mapComposableArrowsObjMk₁Iso (homOfLE (data.le₁₂' pq hi hj))).symm ≪≫
    (F.mapComposableArrows 1).mapIso (firstPageIndexArrowIso data pq i j hi hj) ≪≫
      F.mapComposableArrowsObjMk₁Iso (homOfLE (data.le₁₂ pq))

/-- Component zero of the mapped interval isomorphism equals
`eqToIso (congrArg F.obj hi)`, the equality isomorphism of the lower endpoints. -/
@[simp]
theorem firstPageMappedIndexArrowIso_app_zero {D : Type*} [Category D] (F : ι ⥤ D)
    (data : SpectralSequenceDataCore ι c r₀) (pq : κ)
    (i j : ι) (hi : i = data.i₁ pq) (hj : j = data.i₂ pq) :
    (firstPageMappedIndexArrowIso F data pq i j hi hj).app 0 =
      eqToIso (congrArg F.obj hi) := by
  subst i
  subst j
  have h : firstPageMappedIndexArrowIso F data pq (data.i₁ pq) (data.i₂ pq)
      rfl rfl = Iso.refl _ := by
    simp only [firstPageMappedIndexArrowIso, firstPageIndexArrowIso_refl,
      Functor.mapIso_refl, Iso.refl_trans, Iso.symm_self_id]
  exact congrArg (fun e => e.app 0) h

/-- Component one of the mapped interval isomorphism equals
`eqToIso (congrArg F.obj hj)`, the equality isomorphism of the upper endpoints. -/
@[simp]
theorem firstPageMappedIndexArrowIso_app_one {D : Type*} [Category D] (F : ι ⥤ D)
    (data : SpectralSequenceDataCore ι c r₀) (pq : κ)
    (i j : ι) (hi : i = data.i₁ pq) (hj : j = data.i₂ pq) :
    (firstPageMappedIndexArrowIso F data pq i j hi hj).app 1 =
      eqToIso (congrArg F.obj hj) := by
  subst i
  subst j
  have h : firstPageMappedIndexArrowIso F data pq (data.i₁ pq) (data.i₂ pq)
      rfl rfl = Iso.refl _ := by
    simp only [firstPageMappedIndexArrowIso, firstPageIndexArrowIso_refl,
      Functor.mapIso_refl, Iso.refl_trans, Iso.symm_self_id]
  exact congrArg (fun e => e.app 1) h

/-- The first-page presentation is natural under endpoint equalities. -/
@[reassoc]
theorem spectralSequenceFirstPageXIso_indexArrow_hom
    (X : SpectralObject C ι) (data : SpectralSequenceDataCore ι c r₀)
    [data.HasFirstPageComputation] [X.HasSpectralSequence data]
    (pq : κ) (i j : ι) (hi : i = data.i₁ pq) (hj : j = data.i₂ pq)
    (n : ℤ) (hn : n = data.deg pq) :
    (X.spectralSequenceFirstPageXIso data pq i j hi hj n hn).hom ≫
        (X.H n).map (firstPageIndexArrowIso data pq i j hi hj).hom =
      (X.spectralSequenceFirstPageXIso data pq (data.i₁ pq) (data.i₂ pq)
        rfl rfl n hn).hom := by
  subst i
  subst j
  rw [firstPageIndexArrowIso_refl]
  simp only [Iso.refl_hom, Functor.map_id, Category.comp_id]

end CategoryTheory.Abelian.SpectralObject
