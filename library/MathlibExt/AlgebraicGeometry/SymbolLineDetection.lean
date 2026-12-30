/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.LineBundlePullback
public import Mathlib.AlgebraicGeometry.FunctionField

/-!
# Detecting maps into a line bundle at field points

Over a nonempty trivializing open of an integral scheme it suffices to use
the spectrum of its function field. After passing to the adjunction, this
is the injectivity of germs of regular functions.
-/

public noncomputable section

open CategoryTheory Opposite
open _root_.AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}}

private theorem generic_injective [IsIntegral X] (U : X.Opens) :
    Function.Injective ((X.fromSpecStalk (genericPoint X)).app U) := by
  by_cases h : Nonempty U
  · have hx : genericPoint X ∈ U :=
      ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using h)
    have : Nonempty ((X.fromSpecStalk (genericPoint X)) ⁻¹ᵁ U) :=
      ⟨⟨IsLocalRing.closedPoint X.functionField, by
        change X.fromSpecStalk (genericPoint X) _ ∈ U
        rw [Scheme.fromSpecStalk_closedPoint]
        exact hx⟩⟩
    rw [Scheme.fromSpecStalk_app hx]
    intro x y hxy
    apply germ_injective_of_isIntegral X _ hx
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso X.functionField).inv).injective
    exact map_injective_of_isIntegral (Spec X.functionField) (homOfLE le_top) hxy
  · intro x y _
    exact TopCat.Presheaf.section_ext X.sheaf U x y fun a ha ↦ (h ⟨⟨a, ha⟩⟩).elim

private theorem into_structure [IsIntegral X] {A : X.Modules}
    {a b : A ⟶ structureModule X}
    (h : (Scheme.Modules.pullback (X.fromSpecStalk (genericPoint X))).map a =
      (Scheme.Modules.pullback (X.fromSpecStalk (genericPoint X))).map b) : a = b := by
  let g := X.fromSpecStalk (genericPoint X)
  let adj := Scheme.Modules.pullbackPushforwardAdjunction g
  let u := (pullbackStructureModuleIso g).hom
  have hu := congrArg (fun k ↦ adj.homEquiv _ _ (k ≫ u)) h
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_left] at hu
  have hu' : adj.homEquiv _ _ u =
      (SheafOfModules.pullbackPushforwardAdjunction g.toRingCatSheafHom).homEquiv _ _
        (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom) := rfl
  rw [hu', SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit] at hu
  ext U x
  apply generic_injective U
  exact congrArg (fun k ↦ k.app U x) hu

private theorem restrict_eq {A L : X.Modules} (a b : A ⟶ L) (U : X.Opens)
    (h : (Scheme.Modules.pullback U.ι).map a = (Scheme.Modules.pullback U.ι).map b)
    {V : X.Opens} (hv : V ≤ U) : a.app V = b.app V := by
  let e := Scheme.Modules.restrictFunctorIsoPullback U.ι
  have eq : (Scheme.Modules.restrictFunctor U.ι).map a =
      (Scheme.Modules.restrictFunctor U.ι).map b := by
    rw [← cancel_mono (e.hom.app L), e.hom.naturality, e.hom.naturality, h]
  have himg : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr hv
  rw [← himg]
  exact congrArg (fun k ↦ k.app (U.ι ⁻¹ᵁ V)) eq

/-- On an integral scheme in universe zero, two morphisms from any module
to a line bundle agree if their pullbacks agree at all field-valued points
in that universe. -/
theorem IsLineBundle.hom_ext_field [IsIntegral X] {A L : X.Modules} (hL : IsLineBundle L)
    {a b : A ⟶ L}
    (h : ∀ (K : Type) [Field K] (f : Spec (.of K) ⟶ X),
      (Scheme.Modules.pullback f).map a = (Scheme.Modules.pullback f).map b) : a = b := by
  ext V s
  refine TopCat.Presheaf.section_ext ⟨L.presheaf, L.isSheaf⟩ V _ _ fun x hx ↦ ?_
  obtain ⟨U, hxU, ⟨e⟩⟩ := hL x
  have : Nonempty U.toScheme := ⟨⟨x, hxU⟩⟩
  have := isIntegral_of_isOpenImmersion U.ι
  let g := U.toScheme.fromSpecStalk (genericPoint U.toScheme)
  have he : (Scheme.Modules.pullback U.ι).map a = (Scheme.Modules.pullback U.ι).map b := by
    rw [← cancel_mono e.hom]
    apply into_structure
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    apply congrArg (· ≫ _)
    let c := Scheme.Modules.pullbackComp g U.ι
    change (Scheme.Modules.pullback U.ι ⋙ Scheme.Modules.pullback g).map a =
      (Scheme.Modules.pullback U.ι ⋙ Scheme.Modules.pullback g).map b
    rw [← cancel_mono (c.hom.app L), c.hom.naturality, c.hom.naturality,
      h U.toScheme.functionField (g ≫ U.ι)]
  let j := homOfLE (inf_le_left : V ⊓ U ≤ V)
  have hx' := TopologicalSpace.Opens.mem_inf.mpr ⟨hx, hxU⟩
  change L.presheaf.germ V x hx (a.app V s) = L.presheaf.germ V x hx (b.app V s)
  rw [← TopCat.Presheaf.germ_res_apply L.presheaf j x hx',
    ← TopCat.Presheaf.germ_res_apply L.presheaf j x hx']
  have e' := restrict_eq a b U he (inf_le_right : V ⊓ U ≤ U)
  apply congrArg (L.presheaf.germ _ x hx')
  exact (PresheafOfModules.naturality_apply a.val j.op s).symm.trans
    ((congrArg (fun k ↦ k (A.presheaf.map j.op s)) e').trans
      (PresheafOfModules.naturality_apply b.val j.op s))

end MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
