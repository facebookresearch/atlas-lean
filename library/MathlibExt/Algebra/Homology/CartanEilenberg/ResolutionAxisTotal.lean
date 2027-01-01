/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TotalComplexExact
public import MathlibExt.Algebra.Homology.TotalComplexSingle
public import MathlibExt.Algebra.Homology.TotalComplexSymmetryDownNat
public import Mathlib.CategoryTheory.Whiskering

/-!
# Totalization along a resolution axis

An augmentation at resolution degree zero gives a morphism to the
componentwise single complex. The finite-diagonal total of a bicomplex
supported in its first degree is naturally its degree-zero complex.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex₂

local notation "cN" => ComplexShape.down ℕ
local notation "cZ" => ComplexShape.down ℤ

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]

/-- View a chain augmentation as a bicomplex morphism in resolution degree zero. -/
def resolutionAxisAugmentation (I : HomologicalComplex₂ C cZ cN)
    {A : ChainComplex C ℤ} (a : I.flip.X 0 ⟶ A)
    (ha : ∀ q : ℤ, (I.X q).d 1 0 ≫ a.f q = 0) :
    I ⟶ ((ChainComplex.single₀ C).mapHomologicalComplex cZ).obj A := by
  let coeff (q : ℤ) : (I.X q).X 0 ⟶ A.X q := a.f q
  have annihilates (q : ℤ) (r : ℕ) (hr : ComplexShape.Rel cN r 0) :
      (I.X q).d r 0 ≫ coeff q = 0 := by
    have k : r = 1 := hr.symm
    subst r
    exact ha q
  let component (q : ℤ) : I.X q ⟶ (ChainComplex.single₀ C).obj (A.X q) :=
    mkHomToSingle (K := I.X q) (j := 0) (coeff q) (annihilates q)
  let e (q : ℤ) : ((ChainComplex.single₀ C).obj (A.X q)).X 0 ≅ A.X q :=
    singleObjXSelf cN 0 (A.X q)
  have component_zero (q : ℤ) : (component q).f 0 = coeff q ≫ (e q).inv :=
    mkHomToSingle_f (K := I.X q) (j := 0) (coeff q) (annihilates q)
  refine { f := component, comm' := ?_ }
  intro i j _
  apply to_single_hom_ext (j := 0)
  change (component i).f 0 ≫ ((ChainComplex.single₀ C).map (A.d i j)).f 0 =
    (I.d i j).f 0 ≫ (component j).f 0
  have map_zero : ((ChainComplex.single₀ C).map (A.d i j)).f 0 =
      (e i).hom ≫ A.d i j ≫ (e j).inv :=
    single_map_f_self cN 0 (A.d i j)
  have comm : coeff i ≫ A.d i j = (I.d i j).f 0 ≫ coeff j := a.comm i j
  rw [component_zero i, component_zero j, map_zero]
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
    congrArg (fun f : (I.X i).X 0 ⟶ A.X j => f ≫ (e j).inv) comm

@[simp]
theorem resolutionAxisAugmentation_f_zero (I : HomologicalComplex₂ C cZ cN)
    {A : ChainComplex C ℤ} (a : I.flip.X 0 ⟶ A)
    (ha : ∀ q : ℤ, (I.X q).d 1 0 ≫ a.f q = 0) (q : ℤ) :
    ((resolutionAxisAugmentation I a ha).f q).f 0 = a.f q := by
  let coeff : (I.X q).X 0 ⟶ A.X q := a.f q
  let e : ((ChainComplex.single₀ C).obj (A.X q)).X 0 ≅ A.X q :=
    singleObjXSelf cN 0 (A.X q)
  have component_zero : ((resolutionAxisAugmentation I a ha).f q).f 0 =
      coeff ≫ e.inv :=
    mkHomToSingle_f (K := I.X q) (j := 0) coeff (fun r hr => by
      have k : r = 1 := hr.symm
      subst r
      exact ha q)
  exact component_zero.trans (Category.comp_id coeff)

theorem resolutionAxisAugmentation_f_ne_zero (I : HomologicalComplex₂ C cZ cN)
    {A : ChainComplex C ℤ} (a : I.flip.X 0 ⟶ A)
    (ha : ∀ q : ℤ, (I.X q).d 1 0 ≫ a.f q = 0) (q : ℤ) (r : ℕ) (hr : r ≠ 0) :
    ((resolutionAxisAugmentation I a ha).f q).f r = 0 :=
  (isZero_single_obj_X cN 0 (A.X q) r hr).eq_of_tgt _ _

variable [HasFiniteCoproducts C]

/-- Naturality of the native signed flip of finite-diagonal totals. -/
theorem totalFlipDownNat_naturality {K L : HomologicalComplex₂ C cN cN} (f : K ⟶ L) :
    total.map ((flipFunctor C cN cN).map f) cN ≫ (L.totalFlipIso cN).hom =
      (K.totalFlipIso cN).hom ≫ total.map f cN := by
  apply HomologicalComplex.hom_ext
  intro n
  apply total.hom_ext
  intro v u h
  let flipMap : K.flip ⟶ L.flip := (flipFunctor C cN cN).map f
  change K.flip.ιTotal cN v u n h ≫
      (total.map flipMap cN ≫ (L.totalFlipIso cN).hom).f n =
    K.flip.ιTotal cN v u n h ≫ ((K.totalFlipIso cN).hom ≫ total.map f cN).f n
  simp only [HomologicalComplex.comp_f]
  have flipMap_at := ιTotal_map (K := K.flip) (L := L.flip) (φ := flipMap) (c₁₂ := cN)
    v u n h
  have h' : ComplexShape.π cN cN cN (u, v) = n := by
    rw [← ComplexShape.π_symm cN cN cN u v, h]
  conv_lhs =>
    rw [← Category.assoc, flipMap_at, Category.assoc, L.ιTotal_totalFlipIso_f_hom cN u v n h]
  conv_rhs =>
    rw [← Category.assoc, K.ιTotal_totalFlipIso_f_hom cN u v n h]
  let component : (K.X u).X v ⟶ (L.X u).X v := (f.f u).f v
  let sign : ℤˣ := ComplexShape.σ cN cN cN u v
  let inclusionK : (K.X u).X v ⟶ (K.total cN).X n := K.ιTotal cN u v n h'
  let inclusionL : (L.X u).X v ⟶ (L.total cN).X n := L.ιTotal cN u v n h'
  let totalMapAt : (K.total cN).X n ⟶ (L.total cN).X n := (total.map f cN).f n
  have summand_map : inclusionK ≫ totalMapAt = component ≫ inclusionL :=
    ιTotal_map (K := K) (L := L) (φ := f) (c₁₂ := cN) u v n h'
  change component ≫ (sign • inclusionL) = (sign • inclusionK) ≫ totalMapAt
  exact (Linear.comp_units_smul (R := ℤ) component sign inclusionL).trans
    ((congrArg (fun g : (K.X u).X v ⟶ (L.total cN).X n => sign • g) summand_map.symm).trans
      (Linear.units_smul_comp (R := ℤ) sign inclusionK totalMapAt).symm)

/-- The native flip isomorphism as a natural transformation. -/
def totalFlipDownNatNatIso :
    flipFunctor C cN cN ⋙ totalFunctor C cN cN cN ≅ totalFunctor C cN cN cN :=
  NatIso.ofComponents (fun K => K.totalFlipIso cN) totalFlipDownNat_naturality

/-- Flipping the complex supported at outer degree zero moves its support to inner degree zero (that
is, to the outer axis). -/
def outerSingleFlipDownNatIso (L : ChainComplex C ℕ) :
    HomologicalComplex₂.flip (c₁ := cN) (c₂ := cN)
        ((ChainComplex.single₀ (ChainComplex C ℕ)).obj L) ≅
      singleMapBicomplexFunctorDownNat.obj L := by
  let S : HomologicalComplex₂ C cN cN := (ChainComplex.single₀ (ChainComplex C ℕ)).obj L
  let e (u : ℕ) : (HomologicalComplex₂.flip S).X u ≅
      (singleMapBicomplexFunctorDownNat.obj L).X u :=
    (singleMapHomologicalComplex (HomologicalComplex.eval C cN u) cN 0).app L
  refine HomologicalComplex.Hom.isoOfComponents e ?_
  intro u u' _
  let g := (ChainComplex.single₀ C).map (L.d u u')
  change (e u).hom ≫ g = (HomologicalComplex₂.flip S).d u u' ≫ (e u').hom
  apply HomologicalComplex.to_single_hom_ext (j := 0) (A := L.X u')
  let component (j : ℕ) : L.X j ⟶ L.X j := (e j).hom.f 0
  let sourceD : L.X u ⟶ L.X u' := ((HomologicalComplex₂.flip S).d u u').f 0
  let targetD : L.X u ⟶ L.X u' := g.f 0
  change component u ≫ targetD = sourceD ≫ component u'
  have component_zero (j : ℕ) : component j = 𝟙 (L.X j) := by
    let E : ChainComplex C ℕ ⥤ C := HomologicalComplex.eval C cN j
    have h : component j = E.map (𝟙 L) ≫ 𝟙 (L.X j) :=
      singleMapHomologicalComplex_hom_app_self E cN 0 L
    exact h.trans ((Category.comp_id (E.map (𝟙 L))).trans (E.map_id L))
  have sourceD_zero : sourceD = L.d u u' := rfl
  have targetD_zero : targetD = L.d u u' := ChainComplex.single₀_map_f_zero (L.d u u')
  rw [component_zero u, component_zero u', sourceD_zero, targetD_zero,
    Category.id_comp, Category.comp_id]

/-- Moving degree-zero support by the native flip is natural in the underlying complex. -/
def outerSingleFlipDownNatNatIso :
    ChainComplex.single₀ (ChainComplex C ℕ) ⋙ flipFunctor C cN cN ≅
      singleMapBicomplexFunctorDownNat :=
  NatIso.ofComponents (fun L => outerSingleFlipDownNatIso (C := C) L) (by
    intro L L' f
    apply HomologicalComplex.hom_ext
    intro u
    apply HomologicalComplex.to_single_hom_ext (j := 0) (A := L'.X u)
    let E : ChainComplex C ℕ ⥤ C := HomologicalComplex.eval C cN u
    let component (X : ChainComplex C ℕ) : X.X u ⟶ X.X u :=
      ((outerSingleFlipDownNatIso X).hom.f u).f 0
    let sourceMap : L.X u ⟶ L'.X u :=
      (((ChainComplex.single₀ (ChainComplex C ℕ)).map f).f 0).f u
    let targetMap : L.X u ⟶ L'.X u := ((ChainComplex.single₀ C).map (f.f u)).f 0
    change sourceMap ≫ component L' = component L ≫ targetMap
    have component_zero (X : ChainComplex C ℕ) : component X = 𝟙 (X.X u) := by
      have h : component X = E.map (𝟙 X) ≫ 𝟙 (X.X u) :=
        singleMapHomologicalComplex_hom_app_self E cN 0 X
      exact h.trans ((Category.comp_id (E.map (𝟙 X))).trans (E.map_id X))
    have sourceMap_zero : sourceMap = f.f u :=
      HomologicalComplex.congr_hom (ChainComplex.single₀_map_f_zero f) u
    have targetMap_zero : targetMap = f.f u := ChainComplex.single₀_map_f_zero (f.f u)
    rw [component_zero L, component_zero L', sourceMap_zero, targetMap_zero,
      Category.id_comp, Category.comp_id])

/-- Totalization of the outer degree-zero complex naturally returns the original complex. -/
def outerSingleDownNatTotalNatIso :
    ChainComplex.single₀ (ChainComplex C ℕ) ⋙ totalFunctor C cN cN cN ≅
      𝟭 (ChainComplex C ℕ) := by
  let S := ChainComplex.single₀ (ChainComplex C ℕ)
  let F := flipFunctor C cN cN
  let T := totalFunctor C cN cN cN
  exact (CategoryTheory.Functor.isoWhiskerLeft S (totalFlipDownNatNatIso (C := C)).symm) ≪≫
    (Functor.associator S F T).symm ≪≫
    (CategoryTheory.Functor.isoWhiskerRight (outerSingleFlipDownNatNatIso (C := C)) T) ≪≫
    singleMapTotalNatIsoDownNat

end HomologicalComplex₂
