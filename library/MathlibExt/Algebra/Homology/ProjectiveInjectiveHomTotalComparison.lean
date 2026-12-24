/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Projective
public import MathlibExt.Algebra.Homology.BicomplexTotalAugmentation
public import MathlibExt.Algebra.Homology.FirstQuadrantTotalQuasiIso
public import MathlibExt.Algebra.Homology.IntegerUnitScaledComplex
public import MathlibExt.Algebra.Homology.TotalComplexSymmetryDownNat
public import MathlibExt.CategoryTheory.Abelian.Injective.OpDuality

/-!
# Comparing projective Hom with its finite-diagonal injective resolution total

For a nonnegative chain complex of projective objects and an injective
resolution of `Y`, the comparison between the Hom complex into `Y` and the
total of the Hom bicomplex into the resolution is a quasi-isomorphism. The
actual comparison on the total is formed in the opposite category, whose coproducts give the
finite-diagonal products used by the cochain comparison.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex HomologicalComplex₂

universe v u

namespace CategoryTheory

/-- The opposite of the abelian Hom group, covariant in the first variable and
in the opposite of the second variable. -/
def oppositeHomBifunctor (C : Type u) [Category.{v} C] [Abelian C] :
    C ⥤ Cᵒᵖ ⥤ AddCommGrpCat.{v}ᵒᵖ where
  obj X := (preadditiveCoyoneda.obj (op X)).op
  map f := NatTrans.op (preadditiveCoyoneda.map f.op)
  map_id X := by
    apply NatTrans.ext
    funext Y
    apply Quiver.Hom.unop_inj
    apply AddCommGrpCat.ext
    intro g
    change 𝟙 X ≫ g = g
    exact Category.id_comp _
  map_comp f g := by
    apply NatTrans.ext
    funext Y
    apply Quiver.Hom.unop_inj
    apply AddCommGrpCat.ext
    intro x
    change (f ≫ g) ≫ x = f ≫ g ≫ x
    exact Category.assoc _ _ _

variable {C : Type u} [Category.{v} C] [Abelian C]

instance oppositeHomBifunctor_additive : (oppositeHomBifunctor C).Additive where
  map_add {X Y} f g := by
    apply NatTrans.ext
    funext Z
    apply Quiver.Hom.unop_inj
    apply AddCommGrpCat.ext
    intro x
    let h : Y ⟶ unop Z := x
    change (f + g) ≫ h = (f ≫ h) + (g ≫ h)
    exact Preadditive.add_comp X Y (unop Z) f g h

instance oppositeHomBifunctor_obj_additive (X : C) :
    ((oppositeHomBifunctor C).obj X).Additive := by
  change (preadditiveCoyoneda.obj (op X)).op.Additive
  infer_instance

/-- The native bicomplex functor of opposite Hom, with the projective degree first. -/
abbrev oppositeHomBicomplexFunctor (P : ChainComplex C ℕ) :=
  ((oppositeHomBifunctor C).mapBifunctorHomologicalComplex
    (ComplexShape.down ℕ) (ComplexShape.down ℕ)).obj P

/-- The chain opposite of the actual projective Hom cochain complex. -/
def oppositeProjectiveHomComplex (P : ChainComplex C ℕ) (Y : C) :
    ChainComplex AddCommGrpCat.{v}ᵒᵖ ℕ :=
  (((oppositeHomBifunctor C) ⋙
    (evaluation Cᵒᵖ AddCommGrpCat.{v}ᵒᵖ).obj (op Y)).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj P

theorem oppositeProjectiveHomComplex_d_unop_apply
    (P : ChainComplex C ℕ) (Y : C) (i j : ℕ) (f : P.X j ⟶ Y) :
    ((oppositeProjectiveHomComplex P Y).d i j).unop f = P.d i j ≫ f :=
  rfl

theorem oppositeHomBicomplex_map_total_quasiIso (P : ChainComplex C ℕ)
    (hP : ∀ p : ℕ, Projective (P.X p))
    {J J' : ChainComplex Cᵒᵖ ℕ} (f : J ⟶ J') [QuasiIso f] :
    QuasiIso (HomologicalComplex₂.total.map
      ((oppositeHomBicomplexFunctor P).map f) (ComplexShape.down ℕ)) := by
  apply HomologicalComplex₂.quasiIso_totalMap_of_objwise_firstQuadrant
  intro p
  let F := preadditiveCoyoneda.obj (op (P.X p))
  letI : F.PreservesEpimorphisms :=
    (Projective.projective_iff_preservesEpimorphisms_preadditiveCoyoneda_obj (P.X p)).mp (hP p)
  letI : F.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels F
  letI : PreservesFiniteColimits F := Functor.preservesFiniteColimits_of_preservesHomology F
  letI : PreservesFiniteLimits F.op := preservesFiniteLimits_op F
  letI : PreservesFiniteColimits F.op := preservesFiniteColimits_op F
  letI : F.op.PreservesHomology := Functor.preservesHomology_of_preservesMonos_and_cokernels F.op
  change QuasiIso ((F.op.mapHomologicalComplex (ComplexShape.down ℕ)).map f)
  exact HomologicalComplex.quasiIso_map_of_preservesHomology (c := ComplexShape.down ℕ) f F.op

/-- The zero-resolution-degree face is the single-complex bicomplex of the
original projective Hom complex. -/
def oppositeHomBicomplexSingleIso (P : ChainComplex C ℕ) (Y : C) :
    (oppositeHomBicomplexFunctor P).obj ((ChainComplex.single₀ Cᵒᵖ).obj (op Y)) ≅
      singleMapBicomplexFunctorDownNat.obj (oppositeProjectiveHomComplex P Y) := by
  let F := oppositeHomBifunctor C
  let K := (ChainComplex.single₀ Cᵒᵖ).obj (op Y)
  let e (p : ℕ) := (HomologicalComplex.singleMapHomologicalComplex
    (F.obj (P.X p)) (ComplexShape.down ℕ) 0).app (op Y)
  refine HomologicalComplex.Hom.isoOfComponents e ?_
  intro p p' _
  let τ := F.map (P.d p p')
  let g := (ChainComplex.single₀ AddCommGrpCat.{v}ᵒᵖ).map (τ.app (op Y))
  change (e p).hom ≫ g =
    (τ.mapHomologicalComplex (ComplexShape.down ℕ)).app K ≫ (e p').hom
  have h : (τ.mapHomologicalComplex (ComplexShape.down ℕ)).app K =
      (e p).hom ≫ g ≫ (e p').inv :=
    HomologicalComplex.natTransMapHomologicalComplex_app_single_obj
      (c := ComplexShape.down ℕ) (τ := τ) 0 (op Y)
  have h' := congrArg (fun k => k ≫ (e p').hom) h
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h'.symm

theorem oppositeHomBicomplexSingleIso_hom_f_zero (P : ChainComplex C ℕ) (Y : C) (p : ℕ) :
    ((oppositeHomBicomplexSingleIso P Y).hom.f p).f 0 ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0
        ((oppositeProjectiveHomComplex P Y).X p)).hom =
      ((oppositeHomBifunctor C).obj (P.X p)).map
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (op Y)).hom := by
  let F : Cᵒᵖ ⥤ AddCommGrpCat.{v}ᵒᵖ := (oppositeHomBifunctor C).obj (P.X p)
  let A := F.obj (((ChainComplex.single₀ Cᵒᵖ).obj (op Y)).X 0)
  let D := ((ChainComplex.single₀ AddCommGrpCat.{v}ᵒᵖ).obj (F.obj (op Y))).X 0
  let e : D ≅ F.obj (op Y) :=
    HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (F.obj (op Y))
  let readout : A ⟶ F.obj (op Y) :=
    F.map (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (op Y)).hom
  let chart : A ⟶ D :=
    ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.down ℕ) 0).hom.app
      (op Y)).f 0
  change chart ≫ e.hom = readout
  have hchart : chart = readout ≫ e.inv :=
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self F (ComplexShape.down ℕ) 0
      (op Y)
  exact (congrArg (fun g : A ⟶ D => g ≫ e.hom) hchart).trans
    ((Category.assoc readout e.inv e.hom).trans
      ((congrArg (fun g : F.obj (op Y) ⟶ F.obj (op Y) => readout ≫ g) e.inv_hom_id).trans
        (Category.comp_id readout)))

/-- The actual fixed-coefficient resolution bicomplex in the opposite category. -/
abbrev projectiveInjectiveHomBicomplex (P : ChainComplex C ℕ) {Y : C}
    (I : InjectiveResolution Y) :=
  (oppositeHomBicomplexFunctor P).obj (injectiveResolutionOpProj I).complex

/-- The bicomplex map to the face of projective Hom with the original coefficient. -/
def projectiveInjectiveHomAugmentation (P : ChainComplex C ℕ) {Y : C}
    (I : InjectiveResolution Y) :
    projectiveInjectiveHomBicomplex P I ⟶
      singleMapBicomplexFunctorDownNat.obj (oppositeProjectiveHomComplex P Y) :=
  (oppositeHomBicomplexFunctor P).map (injectiveResolutionOpProj I).π ≫
    (oppositeHomBicomplexSingleIso P Y).hom

/-- In the opposite total, the injective degree is first. Its unop has the
injective differential plus the projective differential with the usual sign. -/
def projectiveInjectiveHomTotalAugmentation (P : ChainComplex C ℕ) {Y : C}
    (I : InjectiveResolution Y) :
    (projectiveInjectiveHomBicomplex P I).flip.total (ComplexShape.down ℕ) ⟶
      oppositeProjectiveHomComplex P Y :=
  ((projectiveInjectiveHomBicomplex P I).totalFlipIso (ComplexShape.down ℕ)).hom ≫
    totalAugmentationDownNat (projectiveInjectiveHomAugmentation P I)

theorem ιTotal_projectiveInjectiveHomTotalAugmentation_zero
    (P : ChainComplex C ℕ) {Y : C} (I : InjectiveResolution Y) (p : ℕ) :
    (projectiveInjectiveHomBicomplex P I).flip.ιTotal
        (ComplexShape.down ℕ) 0 p p (Nat.zero_add p) ≫
      (projectiveInjectiveHomTotalAugmentation P I).f p =
    ((oppositeHomBifunctor C).obj (P.X p)).map
      ((injectiveResolutionOpProj I).π.f 0 ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (op Y)).hom) := by
  let B := projectiveInjectiveHomBicomplex P I
  let f := projectiveInjectiveHomAugmentation P I
  let t := (B.totalFlipIso (ComplexShape.down ℕ)).hom
  have hflip : B.flip.ιTotal (ComplexShape.down ℕ) 0 p p (Nat.zero_add p) ≫ t.f p =
      B.ιTotal (ComplexShape.down ℕ) p 0 p (Nat.add_zero p) := by
    have hs : ComplexShape.σ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
        (ComplexShape.down ℕ) p 0 = 1 := by
      change (-1 : ℤˣ) ^ (p * 0) = 1
      rw [Nat.mul_zero, pow_zero]
    simpa only [hs, one_smul] using
      B.ιTotal_totalFlipIso_f_hom (ComplexShape.down ℕ) p 0 p (Nat.zero_add p)
  let F : Cᵒᵖ ⥤ AddCommGrpCat.{v}ᵒᵖ := (oppositeHomBifunctor C).obj (P.X p)
  let K := (ChainComplex.single₀ Cᵒᵖ).obj (op Y)
  let e₀ : K.X 0 ≅ op Y := HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (op Y)
  let π₀ : (injectiveResolutionOpProj I).complex.X 0 ⟶ K.X 0 :=
    (injectiveResolutionOpProj I).π.f 0
  let chart := ((oppositeHomBicomplexSingleIso P Y).hom.f p).f 0
  let readout := (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0
    ((oppositeProjectiveHomComplex P Y).X p)).hom
  have hchart : chart ≫ readout = F.map e₀.hom :=
    oppositeHomBicomplexSingleIso_hom_f_zero P Y p
  have hrow : (f.f p).f 0 ≫ readout = F.map (π₀ ≫ e₀.hom) := by
    change (F.map π₀ ≫ chart) ≫ readout = F.map (π₀ ≫ e₀.hom)
    exact (Category.assoc (F.map π₀) chart readout).trans
      ((congrArg (fun g : F.obj (K.X 0) ⟶ F.obj (op Y) => F.map π₀ ≫ g) hchart).trans
        (F.map_comp π₀ e₀.hom).symm)
  let inclusion : (B.X p).X 0 ⟶ (B.flip.total (ComplexShape.down ℕ)).X p :=
    B.flip.ιTotal (ComplexShape.down ℕ) 0 p p (Nat.zero_add p)
  let totalAt := (totalAugmentationDownNat f).f p
  have hflipAt : inclusion ≫ t.f p = B.ιTotal (ComplexShape.down ℕ) p 0 p (Nat.add_zero p) :=
    hflip
  change inclusion ≫ t.f p ≫ totalAt = F.map (π₀ ≫ e₀.hom)
  exact (Category.assoc inclusion (t.f p) totalAt).symm.trans
    ((congrArg (fun g : (B.X p).X 0 ⟶ (B.total (ComplexShape.down ℕ)).X p =>
        g ≫ totalAt) hflipAt).trans
      ((ιTotal_comp_totalAugmentationDownNat_zero f p).trans hrow))

theorem ιTotal_projectiveInjectiveHomTotalAugmentation_pos
    (P : ChainComplex C ℕ) {Y : C} (I : InjectiveResolution Y)
    (v p n : ℕ) (hn : v + p = n) (hv : v ≠ 0) :
    (projectiveInjectiveHomBicomplex P I).flip.ιTotal (ComplexShape.down ℕ) v p n hn ≫
      (projectiveInjectiveHomTotalAugmentation P I).f n = 0 := by
  let B := projectiveInjectiveHomBicomplex P I
  let f := projectiveInjectiveHomAugmentation P I
  let t := (B.totalFlipIso (ComplexShape.down ℕ)).hom
  have hn' : p + v = n := (Nat.add_comm p v).trans hn
  have hf : (f.f p).f v = 0 :=
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
      ((oppositeProjectiveHomComplex P Y).X p) v hv).eq_of_tgt _ _
  have hε : B.ιTotal (ComplexShape.down ℕ) p v n hn' ≫
      (totalAugmentationDownNat f).f n = 0 := by
    rw [ιTotal_comp_totalAugmentationDownNat f p v n hn', hf, zero_comp]
  let flipInclusion : (B.X p).X v ⟶ (B.flip.total (ComplexShape.down ℕ)).X n :=
    B.flip.ιTotal (ComplexShape.down ℕ) v p n hn
  let inclusion := B.ιTotal (ComplexShape.down ℕ) p v n hn'
  let totalAt := (totalAugmentationDownNat f).f n
  let sign : ℤˣ := ComplexShape.σ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
    (ComplexShape.down ℕ) p v
  have hflip : flipInclusion ≫ t.f n = sign • inclusion :=
    B.ιTotal_totalFlipIso_f_hom (ComplexShape.down ℕ) p v n hn
  have hzero : sign • (0 : (B.X p).X v ⟶ (oppositeProjectiveHomComplex P Y).X n) = 0 := by
    change (sign : ℤ) • (0 : (B.X p).X v ⟶ (oppositeProjectiveHomComplex P Y).X n) = 0
    exact smul_zero (A := (B.X p).X v ⟶ (oppositeProjectiveHomComplex P Y).X n)
      (sign : ℤ)
  have hsigned : (sign • inclusion) ≫ totalAt = 0 :=
    (Linear.units_smul_comp (R := ℤ) sign inclusion totalAt).trans
      ((congrArg (fun g : (B.X p).X v ⟶ (oppositeProjectiveHomComplex P Y).X n =>
          sign • g) hε).trans hzero)
  change flipInclusion ≫ t.f n ≫ totalAt = 0
  exact (Category.assoc flipInclusion (t.f n) totalAt).symm.trans
    ((congrArg (fun g : (B.X p).X v ⟶ (B.total (ComplexShape.down ℕ)).X n =>
        g ≫ totalAt) hflip).trans hsigned)

theorem projectiveInjectiveHomTotalAugmentation_quasiIso
    (P : ChainComplex C ℕ) (hP : ∀ p : ℕ, Projective (P.X p))
    {Y : C} (I : InjectiveResolution Y) :
    QuasiIso (projectiveInjectiveHomTotalAugmentation P I) := by
  let f := (oppositeHomBicomplexFunctor P).map (injectiveResolutionOpProj I).π
  let e := oppositeHomBicomplexSingleIso P Y
  letI : QuasiIso (total.map f (ComplexShape.down ℕ)) :=
    oppositeHomBicomplex_map_total_quasiIso P hP (injectiveResolutionOpProj I).π
  letI : IsIso (total.map e.hom (ComplexShape.down ℕ)) :=
    (total.mapIso e (ComplexShape.down ℕ)).isIso_hom
  change QuasiIso (((projectiveInjectiveHomBicomplex P I).totalFlipIso
      (ComplexShape.down ℕ)).hom ≫
    total.map (f ≫ e.hom) (ComplexShape.down ℕ) ≫ (single₀MapTotalIso _).hom)
  rw [HomologicalComplex₂.total.map_comp]
  infer_instance

/-- The left fixed-row comparison into the finite-diagonal product total. -/
def projectiveInjectiveHomCoaugmentation (P : ChainComplex C ℕ) {Y : C}
    (I : InjectiveResolution Y) :
    (oppositeProjectiveHomComplex P Y).unop ⟶
      ((projectiveInjectiveHomBicomplex P I).flip.total (ComplexShape.down ℕ)).unop :=
  (HomologicalComplex.unopFunctor AddCommGrpCat.{v} (ComplexShape.down ℕ)).map
    (projectiveInjectiveHomTotalAugmentation P I).op

/-- For a projective resolution of `X` and an injective resolution of `Y`, the comparison from the
Hom complex into `Y` to the finite-diagonal product total is a quasi-isomorphism. -/
theorem projectiveInjectiveHomCoaugmentation_quasiIso
    {X Y : C} (P : ProjectiveResolution X) (I : InjectiveResolution Y) :
    QuasiIso (projectiveInjectiveHomCoaugmentation P.complex I) :=
  (HomologicalComplex.quasiIso_unopFunctor_map_iff
    (projectiveInjectiveHomTotalAugmentation P.complex I)).mpr
      (projectiveInjectiveHomTotalAugmentation_quasiIso P.complex P.projective I)

end CategoryTheory

namespace HomologicalComplex

variable {D : Type*} [Category* D] [Abelian D] {K L : CochainComplex D ℕ}

/-- Simultaneously scaling the two differentials leaves the components of a
cochain map unchanged. -/
def integerUnitScaledNatCochainMap (a : ℤˣ) (f : K ⟶ L) :
    K.integerUnitScaled a ⟶ L.integerUnitScaled a where
  f := f.f
  comm' i j _ := by
    change f.f i ≫ (a • L.d i j) = (a • K.d i j) ≫ f.f j
    rw [Linear.comp_units_smul, Linear.units_smul_comp, f.comm]

/-- The natural-degree gauge for a fixed unit on cochain differentials. -/
def integerUnitScaledNatCochainIso (K : CochainComplex D ℕ) (a : ℤˣ) :
    K ≅ K.integerUnitScaled a :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => ShortComplex.unitSmulSelfIso (a ^ n) (K.X n))
    (fun i j h => by
      have hj : i + 1 = j := h
      subst j
      change (a ^ i • 𝟙 (K.X i)) ≫ (a • K.d i (i + 1)) =
        K.d i (i + 1) ≫ (a ^ (i + 1) • 𝟙 (K.X (i + 1)))
      rw [Linear.units_smul_comp, Category.id_comp, Linear.comp_units_smul,
        Category.comp_id, ← mul_smul, pow_succ])

theorem integerUnitScaledNatCochainMap_quasiIso (a : ℤˣ) (f : K ⟶ L) [QuasiIso f] :
    QuasiIso (integerUnitScaledNatCochainMap a f) := by
  let e := integerUnitScaledNatCochainIso K a
  let e' := integerUnitScaledNatCochainIso L a
  let f' := integerUnitScaledNatCochainMap a f
  have h : e.hom ≫ f' = f ≫ e'.hom := by
    apply HomologicalComplex.hom_ext
    intro n
    change (a ^ n • 𝟙 (K.X n)) ≫ f.f n = f.f n ≫ (a ^ n • 𝟙 (L.X n))
    rw [Linear.units_smul_comp, Linear.comp_units_smul, Category.id_comp, Category.comp_id]
  letI : QuasiIso (e.hom ≫ f') := by
    rw [h]
    infer_instance
  exact quasiIso_of_comp_left e.hom f'

end HomologicalComplex

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The fixed-q comparison after applying the common row sign to its source
and target differentials. -/
theorem projectiveInjectiveHomSignedCoaugmentation_quasiIso
    {X Y : C} (P : ProjectiveResolution X) (I : InjectiveResolution Y) (q : ℤ) :
    QuasiIso (integerUnitScaledNatCochainMap q.negOnePow
      (projectiveInjectiveHomCoaugmentation P.complex I)) := by
  refine @HomologicalComplex.integerUnitScaledNatCochainMap_quasiIso AddCommGrpCat.{v} _ _ _ _
    q.negOnePow (projectiveInjectiveHomCoaugmentation P.complex I) ?_
  exact projectiveInjectiveHomCoaugmentation_quasiIso P I

end CategoryTheory
