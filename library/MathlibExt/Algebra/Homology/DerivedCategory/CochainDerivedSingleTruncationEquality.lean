/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainHomologyToTruncGE
public import MathlibExt.Algebra.Homology.DerivedCategory.SingleDerivedHomologyCharacteristic
public import MathlibExt.Algebra.Homology.DerivedCategory.DerivedSingleTruncationHomologyCharacteristic
public import MathlibExt.Algebra.Homology.DerivedCategory.SingleToLowerBoundedHomologyDetection

/-!
# The cochain and derived single-to-truncation maps agree

The native source homology chart determines the single comparison. Its
homology characteristic, the actual cochain map and the truncation-unit
characteristic give the derived map's homology. Homology detects a map from
a single object to the lower range, proving equality of the original maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace CochainComplex.Plus

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The original cochain homology single object is bounded below in its own degree. -/
def singleHomologyObject (K : CochainComplex.Plus C) (n : ℤ) : CochainComplex.Plus C :=
  ⟨(HomologicalComplex.single C (ComplexShape.up ℤ) n).obj (K.obj.homology n),
    ⟨n, by infer_instance⟩⟩

/-- The actual cochain single-to-truncation map is a bounded-below cochain morphism. -/
def singleHomologyToGoodTruncGE (K : CochainComplex.Plus C) (n : ℤ) :
    singleHomologyObject K n ⟶ goodTruncGE K n :=
  ObjectProperty.homMk (CochainComplex.homologyToGoodTruncGE K.obj n)

end CochainComplex.Plus

namespace DerivedCategory.Plus

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The cochain single map has the native derived-single homology characteristic before truncation. -/
lemma cochainSingleToTruncGE_homology (K : CochainComplex.Plus C) (n : ℤ) :
    (homologyFunctor C n).map (cochainSingleDerivedHomologyIso K n).inv ≫
        (homologyFunctor C n).map (Q.map
          (CochainComplex.Plus.singleHomologyToGoodTruncGE K n)) =
      (singleFunctorCompHomologyFunctorIso (C := C) n).hom.app
          ((homologyFunctor C n).obj (Q.obj K)) ≫
        (homologyFunctor C n).map (Q.map (CochainComplex.Plus.goodTruncGEπ K n)) := by
  let H := homologyFunctor C n
  let M := K.obj.homology n
  let E := H.mapIso (cochainSingleDerivedHomologyIso K n)
  let S := (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj M
  let dS := (DerivedCategory.homologyFunctorFactors C n).app S
  let dA := (DerivedCategory.homologyFunctorFactors C n).app K.obj
  let dL := (DerivedCategory.homologyFunctorFactors C n).app (K.obj.truncGE n)
  let ηc := (HomologicalComplex.homologyFunctorSingleIso C (ComplexShape.up ℤ) n).app M
  let ηD := (singleFunctorCompHomologyFunctorIso (C := C) n).app (H.obj (Q.obj K))
  let λ := CochainComplex.homologyToGoodTruncGE K.obj n
  let q := Q.map (CochainComplex.Plus.goodTruncGEπ K n)
  have hκ : E.hom ≫ ηD.hom = dS.hom ≫ ηc.hom ≫ dA.inv := by
    have h := (singleFunctorCompHomologyFunctorIso (C := C) n).hom.naturality dA.inv
    change E.hom ≫ ηD.hom =
      (singleFunctorCompHomologyFunctorIso (C := C) n).hom.app M ≫ dA.inv at h
    rw [singleFunctorCompHomologyFunctorIso_cochain] at h
    exact h
  have hλ : H.map (Q.map (CochainComplex.Plus.singleHomologyToGoodTruncGE K n)) ≫
      dL.hom = dS.hom ≫ homologyMap λ n :=
    (DerivedCategory.homologyFunctorFactors C n).hom.naturality λ
  have hπ : dA.inv ≫ H.map q = homologyMap (K.obj.πTruncGE n) n ≫ dL.inv :=
    ((DerivedCategory.homologyFunctorFactors C n).inv.naturality (K.obj.πTruncGE n)).symm
  apply (cancel_epi E.hom).1
  change E.hom ≫ (E.inv ≫ H.map (Q.map
      (CochainComplex.Plus.singleHomologyToGoodTruncGE K n))) =
    E.hom ≫ (ηD.hom ≫ H.map q)
  rw [E.hom_inv_id_assoc]
  calc
    _ = (H.map (Q.map (CochainComplex.Plus.singleHomologyToGoodTruncGE K n)) ≫
        dL.hom) ≫ dL.inv := by rw [Category.assoc, dL.hom_inv_id, Category.comp_id]
    _ = (dS.hom ≫ homologyMap λ n) ≫ dL.inv := by rw [hλ]
    _ = dS.hom ≫ ηc.hom ≫ homologyMap (K.obj.πTruncGE n) n ≫ dL.inv := by
      rw [CochainComplex.homologyToGoodTruncGE_homologyMap]
      simp only [Category.assoc]
    _ = dS.hom ≫ ηc.hom ≫ dA.inv ≫ H.map q := by rw [← hπ]
    _ = (E.hom ≫ ηD.hom) ≫ H.map q := by rw [hκ]; simp only [Category.assoc]
    _ = _ := Category.assoc _ _ _

/-- Canonical single and truncation comparisons identify the actual cochain and derived maps. -/
lemma cochainSingleToTruncGE_eq_homologyToTruncGE (K : CochainComplex.Plus C) (n : ℤ) :
    (cochainSingleDerivedHomologyIso K n).inv ≫
        Q.map (CochainComplex.Plus.singleHomologyToGoodTruncGE K n) ≫
          (cochainDerivedTruncGEIso K n).hom =
      (homologyToTruncGE (C := C) n).app (Q.obj K) := by
  apply fromSingle_hom_ext_of_homologyMap n
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc, cochainSingleToTruncGE_homology, Category.assoc,
    ← Functor.map_comp, cochainDerivedTruncGEIso_projection,
    homologyToTruncGE_homology_characteristic]

end DerivedCategory.Plus
