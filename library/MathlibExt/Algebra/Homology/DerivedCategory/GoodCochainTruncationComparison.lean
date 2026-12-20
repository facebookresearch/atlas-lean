/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.TruncGELTSingle
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Comparing good cochain truncation with derived truncation

The native good cochain truncation has the retained cohomology and lies in
the required lower range. Applying derived truncation to its projection is
therefore invertible. The inverse and the truncation unit construct the
comparison, whose characteristic retains the original cochain projection.
The single-object comparison uses the native source homology factorization.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace CochainComplex.Plus

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Good cochain truncation defines an object of the native bounded-below category. -/
def goodTruncGE (K : CochainComplex.Plus C) (n : ℤ) : CochainComplex.Plus C :=
  ⟨K.obj.truncGE n, ⟨n, by infer_instance⟩⟩

/-- The original cochain truncation projection is a morphism of bounded-below complexes. -/
def goodTruncGEπ (K : CochainComplex.Plus C) (n : ℤ) : K ⟶ goodTruncGE K n :=
  ObjectProperty.homMk (K.obj.πTruncGE n)

end CochainComplex.Plus

namespace DerivedCategory.Plus

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

private lemma goodTruncGE_Q_isGE (K : CochainComplex.Plus C) (n : ℤ) :
    (Q.obj (CochainComplex.Plus.goodTruncGE K n)).IsGE n := by
  rw [← isGE_ι_obj_iff]
  change (DerivedCategory.Q.obj (K.obj.truncGE n)).IsGE n
  infer_instance

private lemma goodTruncGEπ_Q_isIso_homology
    (K : CochainComplex.Plus C) (n i : ℤ) (hi : n ≤ i) :
    IsIso ((homologyFunctor C i).map
      (Q.map (CochainComplex.Plus.goodTruncGEπ K n))) := by
  letI : QuasiIsoAt (K.obj.πTruncGE n) i :=
    CochainComplex.quasiIsoAt_πTruncGE K.obj n i hi
  change IsIso ((DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor C i).map
    (K.obj.πTruncGE n))
  rw [NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors C i)
    (K.obj.πTruncGE n)]
  infer_instance

private lemma goodTruncGEπ_truncGE_Q_isIso (K : CochainComplex.Plus C) (n : ℤ) :
    IsIso (((TStructure.t (C := C)).truncGE n).map
      (Q.map (CochainComplex.Plus.goodTruncGEπ K n))) := by
  rw [isIso_iff]
  intro i
  by_cases hi : n ≤ i
  · change IsIso ((((TStructure.t (C := C)).truncGE n) ⋙ homologyFunctor C i).map
      (Q.map (CochainComplex.Plus.goodTruncGEπ K n)))
    rw [← NatIso.isIso_map_iff (truncGECompHomologyFunctorIso n i hi)
      (Q.map (CochainComplex.Plus.goodTruncGEπ K n))]
    exact goodTruncGEπ_Q_isIso_homology K n i hi
  · let R := (TStructure.t (C := C)).truncGE n
    let q := Q.map (CochainComplex.Plus.goodTruncGEπ K n)
    have hx := isZero_homology_of_isGE (R.obj (Q.obj K)) n i (by omega)
    have hy := isZero_homology_of_isGE
      (R.obj (Q.obj (CochainComplex.Plus.goodTruncGE K n))) n i (by omega)
    have h : (homologyFunctor C i).map (R.map q) = (hx.iso hy).hom := hx.eq_of_src _ _
    rw [h]
    infer_instance

/-- The actual intelligent cochain truncation is the derived truncation of its localization. -/
def cochainDerivedTruncGEIso (K : CochainComplex.Plus C) (n : ℤ) :
    Q.obj (CochainComplex.Plus.goodTruncGE K n) ≅
      ((TStructure.t (C := C)).truncGE n).obj (Q.obj K) := by
  let B := Q.obj (CochainComplex.Plus.goodTruncGE K n)
  let q := Q.map (CochainComplex.Plus.goodTruncGEπ K n)
  let R := (TStructure.t (C := C)).truncGE n
  letI : B.IsGE n := goodTruncGE_Q_isGE K n
  letI : IsIso (R.map q) := goodTruncGEπ_truncGE_Q_isIso K n
  exact asIso (((TStructure.t (C := C)).truncGEπ n).app B) ≪≫ (asIso (R.map q)).symm

/-- The constructed truncation comparison retains the original cochain projection. -/
@[reassoc]
lemma cochainDerivedTruncGEIso_projection (K : CochainComplex.Plus C) (n : ℤ) :
    Q.map (CochainComplex.Plus.goodTruncGEπ K n) ≫
      (cochainDerivedTruncGEIso K n).hom =
        ((TStructure.t (C := C)).truncGEπ n).app (Q.obj K) := by
  let B := Q.obj (CochainComplex.Plus.goodTruncGE K n)
  let q := Q.map (CochainComplex.Plus.goodTruncGEπ K n)
  let R := (TStructure.t (C := C)).truncGE n
  letI : B.IsGE n := goodTruncGE_Q_isGE K n
  letI : IsIso (R.map q) := goodTruncGEπ_truncGE_Q_isIso K n
  let e := asIso (R.map q)
  dsimp only [cochainDerivedTruncGEIso, Iso.trans_hom, Iso.symm_hom, asIso_hom]
  change q ≫ (((TStructure.t (C := C)).truncGEπ n).app B ≫ e.inv) = _
  rw [← Category.assoc, ((TStructure.t (C := C)).truncGEπ n).naturality q,
    Category.assoc, e.hom_inv_id, Category.comp_id]

/-- The single comparison includes the original cochain-to-derived homology chart. -/
def cochainSingleDerivedHomologyIso (K : CochainComplex.Plus C) (n : ℤ) :
    Q.obj (⟨(HomologicalComplex.single C (ComplexShape.up ℤ) n).obj
      (K.obj.homology n), ⟨n, by infer_instance⟩⟩ : CochainComplex.Plus C) ≅
        (singleFunctor C n).obj ((homologyFunctor C n).obj (Q.obj K)) :=
  (singleFunctor C n).mapIso ((DerivedCategory.homologyFunctorFactors C n).symm.app K.obj)

end DerivedCategory.Plus
