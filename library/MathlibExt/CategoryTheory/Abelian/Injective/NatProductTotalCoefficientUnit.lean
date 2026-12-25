/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.TotalComplexMap
public import MathlibExt.Algebra.Homology.NatInjectiveResolutionTotal
public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# The actual coefficient unit of a given injective product-total model

Let $I$ be a given injective resolution of $Y$, and let $F:C\to D$ be
additive. Its existing native Nat product-total model has finite diagonals.
The canonical coefficient comparison therefore identifies the original
mapped-cell total with $FI$, with no exactness assumption on $F$.

The actual product-total augmentation retains $F$ of the original
augmentation $I.\iota$. Its degree-zero cycle and homology readers give the
ordinary right-derived unit through the same given-resolution chart.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂ Opposite

universe u v uD vD

namespace CategoryTheory.InjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable {Y : C} (I : InjectiveResolution Y) (F : C ⥤ D) [F.Additive]

local notation "B" => I.natProductModelBicomplex
local notation "BF" => mapBicomplex F.op B
local notation "TF" => natOppositeTotal BF
local notation "FI" => CategoryTheory.Functor.obj
  (CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℕ))
  (CategoryTheory.InjectiveResolution.cocomplex I)

/-- **The original finite-diagonal coefficient chart.** The actual
mapped-cell product total is compared with $F$ of the original native
product-total model using preservation of its finite fibers.
-/
def natProductModelCoefficientIso :
    (F.mapHomologicalComplex (.up ℕ)).obj (natOppositeTotal B) ≅ TF :=
  (unopFunctor D (.down ℕ)).mapIso
    (mapTotalIsoOfHasTotal F.op (.down ℕ) B).symm.op

/-- **The actual mapped total computes the same given resolution.**
Compose the original coefficient chart with $F$ of the existing original
product-model isomorphism to recover $FI$.
-/
def natProductModelCoefficientResolutionIso : TF ≅ FI :=
  (natProductModelCoefficientIso I F).symm ≪≫
    (F.mapHomologicalComplex (.up ℕ)).mapIso I.natProductModelIso

/-- **The actual coefficient product-total augmentation.** It is $F$
of the given native model augmentation followed by the original finite
coefficient comparison.
-/
def natProductModelCoefficientAugmentation :
    (F.mapHomologicalComplex (.up ℕ)).obj ((CochainComplex.single₀ C).obj Y) ⟶ TF :=
  (F.mapHomologicalComplex (.up ℕ)).map I.natProductModelAugmentation ≫
    (natProductModelCoefficientIso I F).hom

/-- **The original augmentation is retained exactly.** Through the
computed resolution chart, the coefficient product-total augmentation is
$F$ of the original given $I.\iota$, as a map of complexes.

Source: derived here.
-/
@[reassoc]
lemma natProductModelCoefficientAugmentation_resolution :
    natProductModelCoefficientAugmentation I F ≫
        (natProductModelCoefficientResolutionIso I F).hom =
      (F.mapHomologicalComplex (.up ℕ)).map I.ι := by
  let G : CochainComplex C ℕ ⥤ CochainComplex D ℕ := F.mapHomologicalComplex (.up ℕ)
  let S := (CochainComplex.single₀ C).obj Y
  let J := natOppositeTotal B
  let a : S ⟶ J := natProductModelAugmentation I
  let e : J ≅ I.cocomplex := natProductModelIso I
  have hMapIso : (G.mapIso e).hom = G.map e.hom := rfl
  have hAug : a ≫ e.hom = I.ι := by
    change (I.ι ≫ e.inv) ≫ e.hom = I.ι
    exact (Category.assoc I.ι e.inv e.hom).trans
      ((congrArg (fun g : I.cocomplex ⟶ I.cocomplex => I.ι ≫ g) e.inv_hom_id).trans
        (Category.comp_id I.ι))
  simp only [natProductModelCoefficientAugmentation, natProductModelCoefficientResolutionIso,
    Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  change G.map a ≫ (G.mapIso e).hom = G.map I.ι
  exact (congrArg (fun g : G.obj J ⟶ G.obj I.cocomplex => G.map a ≫ g) hMapIso).trans
    ((G.map_comp a e.hom).symm.trans (congrArg (fun g : S ⟶ I.cocomplex => G.map g) hAug))

/-- **The actual degree-zero product-total cycle unit.** Apply the
original mapped augmentation-to-cycles map of $I$ and the cycles map of
the inverse computed resolution chart.
-/
def natProductModelCoefficientCycleUnit : F.obj Y ⟶ HomologicalComplex.cycles TF 0 :=
  I.toRightDerivedZero' F ≫ cyclesMap (natProductModelCoefficientResolutionIso I F).inv 0

/-- **The cycle unit reads the actual original augmentation component.**
Its inclusion in the original mapped-cell total is exactly the degree-zero
component of the actual coefficient product-total augmentation.

Source: derived here.
-/
@[reassoc]
lemma natProductModelCoefficientCycleUnit_inclusion :
    natProductModelCoefficientCycleUnit I F ≫ HomologicalComplex.iCycles TF 0 =
      (natProductModelCoefficientAugmentation I F).f 0 := by
  let K : CochainComplex D ℕ := TF
  let L : CochainComplex D ℕ := FI
  let e : K.X 0 ≅ L.X 0 := HomologicalComplex.Hom.isoApp (natProductModelCoefficientResolutionIso I F) 0
  let t : F.obj Y ⟶ L.cycles 0 := I.toRightDerivedZero' F
  let g : L.cycles 0 ⟶ K.cycles 0 := cyclesMap (natProductModelCoefficientResolutionIso I F).inv 0
  let j := K.iCycles 0
  let k := L.iCycles 0
  have h := congrArg (fun f => f.f 0) (natProductModelCoefficientAugmentation_resolution I F)
  change (natProductModelCoefficientAugmentation I F).f 0 ≫ e.hom = F.map (I.ι.f 0) at h
  have hSquare : g ≫ j = k ≫ e.inv :=
    cyclesMap_i (natProductModelCoefficientResolutionIso I F).inv 0
  have hCancel : (k ≫ e.inv) ≫ e.hom = k :=
    (Category.assoc k e.inv e.hom).trans
      ((congrArg (fun v : L.X 0 ⟶ L.X 0 => k ≫ v) e.inv_hom_id).trans (Category.comp_id k))
  have hRead : t ≫ k = F.map (I.ι.f 0) := toRightDerivedZero'_comp_iCycles I F
  have hAssoc : ((t ≫ g) ≫ j) ≫ e.hom = t ≫ ((g ≫ j) ≫ e.hom) :=
    (congrArg (fun v : F.obj Y ⟶ K.X 0 => v ≫ e.hom) (Category.assoc t g j)).trans
      (Category.assoc t (g ≫ j) e.hom)
  apply (cancel_mono e.hom).1
  change ((t ≫ g) ≫ j) ≫ e.hom = (natProductModelCoefficientAugmentation I F).f 0 ≫ e.hom
  exact hAssoc.trans
    ((congrArg (fun v : L.cycles 0 ⟶ K.X 0 => t ≫ (v ≫ e.hom)) hSquare).trans
      ((congrArg (fun v : L.cycles 0 ⟶ L.X 0 => t ≫ v) hCancel).trans (hRead.trans h.symm)))

/-- **The actual product-total degree-zero homology unit.** Project the
original cycle unit to the original mapped-cell total homology.
-/
def natProductModelCoefficientHomologyUnit : F.obj Y ⟶ HomologicalComplex.homology TF 0 :=
  natProductModelCoefficientCycleUnit I F ≫ HomologicalComplex.homologyπ TF 0

variable [HasInjectiveResolutions C]

/-- **The original product-total ordinary right-derived chart.** Its
homology isomorphism is computed from the same given resolution, without
choosing another model or assuming a value of $R^nF$.
-/
def natProductModelCoefficientRightDerivedIso (n : ℕ) :
    HomologicalComplex.homology TF n ≅ (F.rightDerived n).obj Y :=
  (HomologicalComplex.homologyFunctor D (.up ℕ) n).mapIso
    (natProductModelCoefficientResolutionIso I F) ≪≫ (I.isoRightDerivedObj F n).symm

/-- **The actual product-total unit is the ordinary derived unit.**
The original cycle and homology projections followed by the computed
right-derived chart give exactly $F\to R^0F$ at $Y$.

Source: derived here.
-/
@[reassoc]
lemma natProductModelCoefficientHomologyUnit_rightDerived :
    natProductModelCoefficientHomologyUnit I F ≫
        (natProductModelCoefficientRightDerivedIso I F 0).hom = F.toRightDerivedZero.app Y := by
  let e := (HomologicalComplex.homologyFunctor D (.up ℕ) 0).mapIso
    (natProductModelCoefficientResolutionIso I F)
  change ((I.toRightDerivedZero' F ≫ cyclesMap (natProductModelCoefficientResolutionIso I F).inv 0) ≫
      HomologicalComplex.homologyπ TF 0) ≫ (e.hom ≫ (I.isoRightDerivedObj F 0).inv) = _
  simp only [Category.assoc]
  rw [← homologyπ_naturality_assoc]
  change I.toRightDerivedZero' F ≫ HomologicalComplex.homologyπ FI 0 ≫ e.inv ≫
    e.hom ≫ (I.isoRightDerivedObj F 0).inv = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact (I.toRightDerivedZero_eq F).symm

end CategoryTheory.InjectiveResolution
