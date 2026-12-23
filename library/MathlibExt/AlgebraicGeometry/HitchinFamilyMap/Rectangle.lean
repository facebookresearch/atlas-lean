/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HitchinFamilyMap.LocalFrame
public import MathlibExt.AlgebraicGeometry.HitchinFamilyMap.ScalarBasis
public import MathlibExt.AlgebraicGeometry.IntegrableHiggsBundles
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

/-!
# Section expansion on rectangular opens of a product

On the product of an affine curve open and a quasi-compact quasi-separated parameter open,
flatness of the curve gives a pushout of rings of functions. A trivialization on the curve factor
identifies the sections of the pullback with finitely supported families indexed by a basis of
parameter functions.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (localPullbackOn)
open MathlibExt.AlgebraicGeometry.IntegrableHiggsBundles

@[expose] public noncomputable section
namespace AlgebraicGeometry.LineSectionBaseChange
variable {C T : ComplexScheme}

/-- The scalar map on the specified open. -/
def constants (X : ComplexScheme) (U : X.left.Opens) : CommRingCat.of ℂ ⟶ Γ(X.left, U) :=
  (Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appLE ⊤ U (by simp)

/-- The curve-side projection of the product over the complex base. -/
abbrev fst (C T : ComplexScheme) := (prod.fst : prod C T ⟶ C).left
/-- The parameter-side projection of the product over the complex base. -/
abbrev snd (C T : ComplexScheme) := (prod.snd : prod C T ⟶ T).left

/-- The intersection of the inverse images of a curve open and a parameter open. -/
def rect (V : C.left.Opens) (U : T.left.Opens) : (prod C T).left.Opens :=
  fst C T ⁻¹ᵁ V ⊓ snd C T ⁻¹ᵁ U

/-- Shrinking the curve open shrinks the corresponding rectangle. -/
lemma rect_mono {V V' : C.left.Opens} (h : V' ≤ V) (U : T.left.Opens) : rect V' U ≤ rect V U :=
  inf_le_inf ((Opens.map (fst C T).base).map (homOfLE h)).le le_rfl

private lemma affine_square [Flat C.hom] {V : C.left.Opens} {U : T.left.Opens} (hV : IsAffineOpen V)
    (hc : IsCompact (X := T.left) U) (hs : IsQuasiSeparated (α := T.left) U) :
    IsPushout (constants C V) (constants T U)
      ((fst C T).appLE V (rect V U) inf_le_left) ((snd C T).appLE U (rect V U) inf_le_right) := by
  have H : IsPullback (fst C T) (snd C T) C.hom T.hom :=
    Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk prod.fst prod.snd) (prodIsProd C T)
  have e := (isIso_pushoutSection_iff H (US := ⊤) (UT := U) (UX := V) (by simp) (by simp)
    (rfl : rect V U = _)).mp
      (isIso_pushoutSection_of_isQuasiSeparated_of_flat_left _ _ _ _ (isAffineOpen_top _) hV hc hs)
  apply e.of_iso (Scheme.ΓSpecIso (.of ℂ)) (.refl _) (.refl _) (.refl _)
  all_goals simp [constants]

/-- The expansion indexed by a vector-space basis of the scalars on the parameter open. -/
def assemble {J : Type} (M : C.left.Modules) (V : C.left.Opens) (U : T.left.Opens)
    (b : J → Γ(T.left, U)) :
    (J →₀ Γ(M, V)) →+ Γ((Scheme.Modules.pullback (fst C T)).obj M, rect V U) :=
  Finsupp.liftAddHom fun j ↦ (snd C T).appLE U (rect V U) inf_le_right (b j) •
    pullAddHom (fst C T) M V (rect V U) inf_le_left

/-- For an affine curve open trivializing the line bundle and a quasi-compact quasi-separated
parameter open, expansion in a basis of parameter functions is bijective. -/
theorem affine_bijective [Flat C.hom] {J : Type} (M : C.left.Modules)
    {V : C.left.Opens} {U : T.left.Opens}
    (hV : IsAffineOpen V) (hc : IsCompact (X := T.left) U) (hsU : IsQuasiSeparated (α := T.left) U)
    (e : (Scheme.Modules.pullback V.ι).obj M ≅ structureModule V) :
    let _sc := (constants T U).hom.toAlgebra
    ∀ b : Module.Basis J ℂ Γ(T.left, U), Function.Bijective (assemble M V U b) := by
  intro _sc b
  obtain ⟨s, hs, ht⟩ := exists_simultaneous_generator (fst C T) M V e
  exact framed_weights ((fst C T).appLE V _ inf_le_left).hom _
    (pullAddHom (fst C T) M V _ inf_le_left)
    (pull_smul _ M _) s hs (ht _ inf_le_left)
    (ring_weights (constants C V) _ _ (affine_square hV hc hsU) b)

/-- The rectangle restrictions as a presheaf on the curve. -/
def rectanglePresheaf (M : C.left.Modules) (U : T.left.Opens) : TopCat.Presheaf Ab C.left :=
  let F : C.left.Opens ⥤ (prod C T).left.Opens :=
    { obj V := rect V U, map i := homOfLE (rect_mono i.le U) }
  F.op ⋙ ((Scheme.Modules.pullback (fst C T)).obj M).presheaf

/-- Expansion commutes with restriction on the curve factor. -/
theorem assemble_res {J : Type} (M : C.left.Modules) (U : T.left.Opens) (b : J → Γ(T.left, U))
    {V V' : C.left.Opens} (h : V' ≤ V) (x : J →₀ Γ(M, V)) :
    (rectanglePresheaf M U).map (homOfLE h).op (assemble M V U b x) =
      assemble M V' U b (x.mapRange (M.presheaf.map (homOfLE h).op)
        (map_zero (M.presheaf.map (homOfLE h).op).hom)) := by
  let N := (Scheme.Modules.pullback (fst C T)).obj M
  let m := N.presheaf.map (homOfLE (rect_mono h U)).op
  let r := Finsupp.mapRange.addMonoidHom (ι := J) (M.presheaf.map (homOfLE h).op).hom
  suffices e : m.hom.comp (assemble M V U b) = (assemble M V' U b).comp r from
    DFunLike.congr_fun e x
  apply Finsupp.addHom_ext
  intro j s
  change m (assemble M V U b (Finsupp.single j s)) = assemble M V' U b
    (Finsupp.mapRange (M.presheaf.map (homOfLE h).op).hom (map_zero _) (Finsupp.single j s))
  simp only [Finsupp.mapRange_single, assemble, Finsupp.liftAddHom_apply_single]
  change N.presheaf.map (homOfLE (rect_mono h U)).op
    ((snd C T).appLE U (rect V U) inf_le_right (b j) •
      localPullbackOn (fst C T) M V (rect V U) inf_le_left s) = _
  rw [N.map_smul]
  refine congrArg₂ (· • ·) ?_ (pull_res (fst C T) M h (rect_mono h U) inf_le_left inf_le_left s)
  exact ConcreteCategory.congr_hom ((snd C T).appLE_map (V := rect V U) inf_le_right
    (homOfLE (rect_mono h U)).op) (b j)

end AlgebraicGeometry.LineSectionBaseChange
