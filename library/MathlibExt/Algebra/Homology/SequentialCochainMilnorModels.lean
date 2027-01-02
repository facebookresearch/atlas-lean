/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.SequentialCochainMilnorNaturality

/-!
# Milnor sequences on specified original limiting cones

An actual limiting cone of a degreewise split inverse cochain tower gives
the same native Roos short exact sequence on its original point. Native
uniqueness of limits supplies the comparison with the chosen limit and
retains every original leg. The corresponding Milnor maps retain the
original cone point, the native connecting map, and the original
homology projections. No homology or model isomorphism is a premise.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory Limits Opposite

namespace HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [HasExactLimitsOfShape (Discrete ℕ) C]
  (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) [HasLimit T]
  (s : ∀ (k : ℕ) (i : ℤ), (T.obj (op k)).X i ⟶ (T.obj (op (k + 1))).X i)
  (hs : ∀ (k : ℕ) (i : ℤ),
    s k i ≫ (T.map (homOfLE (Nat.le_succ k)).op).f i = 𝟙 _)
  (c : Cone T) (hc : IsLimit c)

local instance sequentialMilnorModelHomologyHasLimit (A : ℕᵒᵖ ⥤ C) : HasLimit A :=
  hasLimit_of_sequential_product_and_kernel A

/-- Native uniqueness compares an actual original limiting point with
the chosen inverse limit. -/
def sequentialCochainOriginalLimitIso : c.pt ≅ limit T :=
  hc.conePointUniqueUpToIso (limit.isLimit T)

/-- The native comparison retains every original cochain cone leg. -/
@[reassoc (attr := simp)]
theorem sequentialCochainOriginalLimitIso_hom_π (k : ℕ) :
    (sequentialCochainOriginalLimitIso T c hc).hom ≫ limit.π T (op k) =
      c.π.app (op k) :=
  IsLimit.conePointUniqueUpToIso_hom_comp hc (limit.isLimit T) (op k)

/-- The original limit point enters the original product by its actual cone legs. -/
def sequentialCochainOriginalToProduct : c.pt ⟶ sequentialProduct T :=
  Pi.lift (fun k : ℕ => c.π.app (op k))

/-- The original product inclusion retains every original cone leg. -/
@[reassoc (attr := simp)]
theorem sequentialCochainOriginalToProduct_π (k : ℕ) :
    sequentialCochainOriginalToProduct T c ≫
        Pi.π (fun k : ℕ => T.obj (op k)) k = c.π.app (op k) :=
  Pi.lift_comp_π (fun j : ℕ => c.π.app (op j)) k

/-- The earned limit comparison identifies the original product inclusion. -/
@[reassoc]
theorem sequentialCochainOriginalLimitIso_hom_toProduct :
    (sequentialCochainOriginalLimitIso T c hc).hom ≫ sequentialLimitToProduct T =
      sequentialCochainOriginalToProduct T c := by
  apply Pi.hom_ext
  intro k
  simp only [Category.assoc, sequentialLimitToProduct_π,
    sequentialCochainOriginalLimitIso_hom_π, sequentialCochainOriginalToProduct_π]

include hc in
/-- The original cone inclusion has zero composite with the literal Roos difference. -/
theorem sequentialCochainOriginalToProduct_difference :
    sequentialCochainOriginalToProduct T c ≫ sequentialDifference T = 0 := by
  rw [← sequentialCochainOriginalLimitIso_hom_toProduct T c hc,
    Category.assoc, sequentialLimitToProduct_comp_difference, comp_zero]

/-- The original cochain point and its original projections form the Roos short complex. -/
def sequentialCochainOriginalRoos : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (sequentialCochainOriginalToProduct T c) (sequentialDifference T)
    (sequentialCochainOriginalToProduct_difference T c hc)

/-- The native chosen-limit Roos complex compares with the original
limiting-point Roos complex, keeping both product objects and difference. -/
def sequentialCochainOriginalRoosIso :
    sequentialLimitShortComplex T ≅ sequentialCochainOriginalRoos T c hc :=
  let R := sequentialLimitShortComplex T
  let S := sequentialCochainOriginalRoos T c hc
  let eL : R.X₁ ≅ S.X₁ := (sequentialCochainOriginalLimitIso T c hc).symm
  let eM : R.X₂ ≅ S.X₂ := Iso.refl R.X₂
  let eR : R.X₃ ≅ S.X₃ := Iso.refl R.X₃
  have hf : eL.inv ≫ R.f = S.f := sequentialCochainOriginalLimitIso_hom_toProduct T c hc
  have hLeft : eL.hom ≫ S.f = R.f ≫ eM.hom :=
    (congrArg (fun f => eL.hom ≫ f) hf.symm).trans
      ((Iso.hom_inv_id_assoc eL R.f).trans (Category.comp_id R.f).symm)
  have hRight : eM.hom ≫ S.g = R.g ≫ eR.hom :=
    (Category.id_comp S.g).trans (Category.comp_id R.g).symm
  ShortComplex.isoMk (S₁ := R) (S₂ := S) eL eM eR hLeft hRight

include s hs in
/-- The actual original limiting point has the native Roos short exact sequence. -/
theorem sequentialCochainOriginalRoos_shortExact :
    (sequentialCochainOriginalRoos T c hc).ShortExact :=
  ShortComplex.shortExact_of_iso (sequentialCochainOriginalRoosIso T c hc)
    (sequentialCochainRoos_shortExact T s hs)

/-- The native connecting map with the original limiting point as its target. -/
def sequentialCochainOriginalConnecting (n : ℤ) :
    (sequentialProduct T).homology (n - 1) ⟶ c.pt.homology n :=
  (sequentialCochainOriginalRoos_shortExact T s hs c hc).δ (n - 1) n
    (by change (n - 1) + 1 = n; omega)

/-- Native connecting-map naturality identifies the original connecting
map, with no sign or normalization premise. -/
theorem sequentialCochainOriginalConnecting_eq (n : ℤ) :
    sequentialCochainOriginalConnecting T s hs c hc n =
      sequentialCochainConnecting T s hs n ≫
        homologyMap (sequentialCochainOriginalLimitIso T c hc).inv n := by
  let R := sequentialLimitShortComplex T
  let S := sequentialCochainOriginalRoos T c hc
  let φ : R ⟶ S := (sequentialCochainOriginalRoosIso T c hc).hom
  let hR : R.ShortExact := sequentialCochainRoos_shortExact T s hs
  let hS : S.ShortExact := sequentialCochainOriginalRoos_shortExact T s hs c hc
  let e : R.X₁ ⟶ S.X₁ := (sequentialCochainOriginalLimitIso T c hc).inv
  let δR : R.X₃.homology (n - 1) ⟶ R.X₁.homology n := sequentialCochainConnecting T s hs n
  let δS : R.X₃.homology (n - 1) ⟶ S.X₁.homology n :=
    sequentialCochainOriginalConnecting T s hs c hc n
  have hn : (ComplexShape.up ℤ).Rel (n - 1) n := by
    change (n - 1) + 1 = n
    omega
  have h : δR ≫ homologyMap e n = homologyMap (𝟙 R.X₃) (n - 1) ≫ δS :=
    HomologicalComplex.HomologySequence.δ_naturality φ hR hS (n - 1) n hn
  have hid : homologyMap (𝟙 R.X₃) (n - 1) ≫ δS = δS :=
    (congrArg (fun f => f ≫ δS) (homologyMap_id R.X₃ (n - 1))).trans (Category.id_comp δS)
  exact (h.trans hid).symm

/-- The canonical Milnor maps on the original specified limiting point. -/
def sequentialCochainMilnorOriginal (n : ℤ) : ShortComplex C :=
  let R := sequentialCochainMilnor T s hs n
  let H := homologyFunctor C (ComplexShape.up ℤ) n
  let e : H.obj c.pt ≅ R.X₂ := H.mapIso (sequentialCochainOriginalLimitIso T c hc)
  have hzero : (R.f ≫ e.inv) ≫ (e.hom ≫ R.g) = 0 :=
    (Category.assoc R.f e.inv (e.hom ≫ R.g)).trans
      ((congrArg (fun f => R.f ≫ f) (Iso.inv_hom_id_assoc e R.g)).trans R.zero)
  ShortComplex.mk (R.f ≫ e.inv) (e.hom ≫ R.g) hzero

/-- The original-point Milnor sequence is compared by the earned
native homology map of the limiting-point isomorphism. -/
def sequentialCochainMilnorOriginalIso (n : ℤ) :
    sequentialCochainMilnor T s hs n ≅ sequentialCochainMilnorOriginal T s hs c hc n :=
  let R := sequentialCochainMilnor T s hs n
  let S := sequentialCochainMilnorOriginal T s hs c hc n
  let H := homologyFunctor C (ComplexShape.up ℤ) n
  let eL : R.X₁ ≅ S.X₁ := Iso.refl R.X₁
  let eM : R.X₂ ≅ S.X₂ := (H.mapIso (sequentialCochainOriginalLimitIso T c hc)).symm
  let eR : R.X₃ ≅ S.X₃ := Iso.refl R.X₃
  have hf : S.f = R.f ≫ eM.hom := rfl
  have hg : S.g = eM.inv ≫ R.g := rfl
  have hLeft : eL.hom ≫ S.f = R.f ≫ eM.hom := (Category.id_comp S.f).trans hf
  have hRight : eM.hom ≫ S.g = R.g ≫ eR.hom :=
    (congrArg (fun f => eM.hom ≫ f) hg).trans
      ((Iso.hom_inv_id_assoc eM R.g).trans (Category.comp_id R.g).symm)
  ShortComplex.isoMk (S₁ := R) (S₂ := S) eL eM eR hLeft hRight

/-- The original limiting point has the canonical Milnor short exact sequence. -/
theorem sequentialCochainMilnorOriginal_shortExact (n : ℤ) :
    (sequentialCochainMilnorOriginal T s hs c hc n).ShortExact :=
  ShortComplex.shortExact_of_iso (sequentialCochainMilnorOriginalIso T s hs c hc n)
    (sequentialCochainMilnor_shortExact T s hs n)

/-- The first Milnor map on the original point reads the native
original-point connecting map of the original Roos short exact sequence. -/
@[reassoc (attr := simp)]
theorem sequentialCochainMilnorOriginal_π_f (n : ℤ) :
    sequentialLimOneπ (sequentialCochainHomologyTower T (n - 1)) ≫
        (sequentialCochainMilnorOriginal T s hs c hc n).f =
      (sequentialCochainProductHomologyIso T (n - 1)).inv ≫
        sequentialCochainOriginalConnecting T s hs c hc n := by
  let R := sequentialCochainMilnor T s hs n
  let A := sequentialCochainHomologyTower T (n - 1)
  let π : sequentialProduct A ⟶ R.X₁ := sequentialLimOneπ A
  let e : R.X₂ ⟶ c.pt.homology n := homologyMap (sequentialCochainOriginalLimitIso T c hc).inv n
  let p := (sequentialCochainProductHomologyIso T (n - 1)).inv
  let δ : (sequentialProduct T).homology (n - 1) ⟶ R.X₂ := sequentialCochainConnecting T s hs n
  have hπ : π ≫ R.f = p ≫ δ := sequentialCochainMilnor_π_f T s hs n
  have hδ : sequentialCochainOriginalConnecting T s hs c hc n = δ ≫ e :=
    sequentialCochainOriginalConnecting_eq T s hs c hc n
  exact (Category.assoc π R.f e).symm.trans
    ((congrArg (fun f => f ≫ e) hπ).trans
      ((Category.assoc p δ e).trans (congrArg (fun f => p ≫ f) hδ.symm)))

/-- The last Milnor map on the original point retains every original
homology projection of its actual limiting cone. -/
@[reassoc (attr := simp)]
theorem sequentialCochainMilnorOriginal_g_π (n : ℤ) (k : ℕ) :
    (sequentialCochainMilnorOriginal T s hs c hc n).g ≫
        limit.π (sequentialCochainHomologyTower T n) (op k) =
      homologyMap (c.π.app (op k)) n := by
  let R := sequentialCochainMilnor T s hs n
  let H := homologyFunctor C (ComplexShape.up ℤ) n
  let a := (sequentialCochainOriginalLimitIso T c hc).hom
  let aH : H.obj c.pt ⟶ R.X₂ := H.map a
  let p : R.X₃ ⟶ H.obj (T.obj (op k)) := limit.π (sequentialCochainHomologyTower T n) (op k)
  let q := limit.π T (op k)
  have h : R.g ≫ p = H.map q := sequentialCochainMilnor_g_π T s hs n k
  have hq : a ≫ q = c.π.app (op k) := sequentialCochainOriginalLimitIso_hom_π T c hc k
  exact (Category.assoc aH R.g p).trans
    ((congrArg (fun f => aH ≫ f) h).trans
      ((H.map_comp a q).symm.trans (congrArg (fun f : c.pt ⟶ T.obj (op k) => H.map f) hq)))

end HomologicalComplex
