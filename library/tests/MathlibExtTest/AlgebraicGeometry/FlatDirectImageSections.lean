/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FlatDirectImageSections

/-! Tests for `MathlibExt.AlgebraicGeometry.FlatDirectImageSections`. -/

open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (localPullback)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

namespace FlatDirectImageSectionsTest

universe u

/-- An isomorphism onto a point has only constant global functions. -/
theorem hasConstantGlobalSections_of_isIso {Ω : Type u} [Field Ω] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of Ω)) [IsIso f] : HasConstantGlobalSections f := by
  have h : IsIso f.appTop := inferInstanceAs (IsIso (f.app ⊤))
  have h' : IsIso ((Scheme.ΓSpecIso (.of Ω)).inv ≫ f.appTop) := IsIso.comp_isIso
  exact ⟨(ConcreteCategory.isIso_iff_bijective _).1 h'⟩

/-- The hypotheses hold for an isomorphism, whose geometric fibres are points. -/
example {C T : Scheme.{u}} (π : C ⟶ T) [IsIso π] {V : T.Opens} (hV : IsAffineOpen V)
    [IsNoetherianRing Γ(T, V)] : Function.Bijective (π.app V) :=
  MathlibExt.AlgebraicGeometry.FlatDirectImage.bijective_app π hV fun _ _ _ _ _ =>
    hasConstantGlobalSections_of_isIso _

/-- The unit section is a basis of the structure sheaf on every geometric fibre, hence over `V`. -/
example {C T : Scheme.{u}} (π : C ⟶ T) [IsIso π] {V : T.Opens} (hV : IsAffineOpen V)
    [IsNoetherianRing Γ(T, V)] :
    Function.Bijective fun v : Unit → Γ(T, V) => ∑ i, (π.app V).hom (v i) •
      restr (structureModule C) (le_top : π ⁻¹ᵁ V ≤ ⊤) (1 : Γ(C, ⊤)) := by
  refine MathlibExt.AlgebraicGeometry.FlatDirectImage.bijective_sum_smul π hV
    (L := structureModule C) (fun _ : Unit => (1 : Γ(C, ⊤)))
    (fun c _ => ⟨(), (isFrameOn_one ⊤).le_frameLocus trivial⟩) fun Ω _ _ p _ => ?_
  have h1 := (hasConstantGlobalSections_of_isIso (pullback.snd π p)).bijective
  have h2 := ((isFrameOn_one (Y := C) ⊤).pullbackGlobal (pullback.fst π p)).bijective_smul_res
    (W := ⊤) le_rfl
  let u : Γ((Scheme.Modules.pullback (pullback.fst π p)).obj (structureModule C), ⊤) :=
    localPullback (pullback.fst π p) (structureModule C) ⊤ (1 : Γ(C, ⊤))
  have h3 : (fun v : Unit → Ω => ∑ i, globalScalarMap (pullback.snd π p) (v i) • u) =
      (fun a => a • restr _ le_rfl u) ∘ globalScalarMap (pullback.snd π p) ∘
        Equiv.funUnique Unit Ω := by
    funext v
    rw [Fintype.sum_unique, Function.comp_apply, restr_self]
    rfl
  rw [h3]
  exact h2.comp (h1.comp (Equiv.bijective _))

end FlatDirectImageSectionsTest
