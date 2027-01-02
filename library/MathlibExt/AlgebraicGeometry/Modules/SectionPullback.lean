/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-!
# Pullbacks of sections of sheaves of modules on schemes

For a morphism of schemes `f : X ⟶ Y` and a sheaf of modules `L` on `Y`:

* `LineBundleTaskContracts.pullbackSection f s` pulls a global section `s`, a morphism
  `structureModule Y ⟶ L` (`LineBundleTaskContracts.Section L`), back to a global section of
  `(Scheme.Modules.pullback f).obj L`, through the comparison of the pullback of the structure
  sheaf with the structure sheaf;
* `ModuleTensorPullbackSections.localPullback f L U s` pulls a section `s` of `L` over an open
  `U` back to a section of `(Scheme.Modules.pullback f).obj L` over `f ⁻¹ᵁ U`, through the unit
  of the pullback–pushforward adjunction.

Under the canonical pullback isomorphism, local-section pullback respects composition.

These definitions keep their names and namespaces from
`MathlibExt.AlgebraicGeometry.LineBundleTaskContracts` and
`MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections`, which import this module; they live
here so that a module can use them with these light imports only.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.LineBundleTaskContracts

open CategoryTheory
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u

/-- The actual structure-sheaf morphisms, equivalently global sections. -/
abbrev Section {X : Scheme.{u}} (L : X.Modules) := structureModule X ⟶ L

/-- The canonical pullback of a section, with its source fixed by the
actual adjunction-induced structure-sheaf comparison. -/
def pullbackSection {X Y : Scheme.{u}} (f : X ⟶ Y) {L : Y.Modules}
    (s : Section L) : Section ((Scheme.Modules.pullback f).obj L) := by
  letI : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward f).IsRightAdjoint
  exact (asIso (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom)).inv ≫
    (Scheme.Modules.pullback f).map s

end MathlibExt.AlgebraicGeometry.LineBundleTaskContracts

namespace MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections

open _root_.CategoryTheory _root_.Opposite
open _root_.AlgebraicGeometry

universe u

/-- The actual pullback of a local section, read through the native unit. -/
def localPullback {X Y : Scheme.{u}} (f : X ⟶ Y) (L : Y.Modules)
    (U : Y.Opens) (s : Γ(L,U)) :
    Γ((Scheme.Modules.pullback f).obj L, f ⁻¹ᵁ U) :=
  (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).val.app (op U)).hom s

end MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections

namespace AlgebraicGeometry.Scheme.Modules.PullSections

open CategoryTheory
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (localPullback)

universe u

/-- Under the canonical composition isomorphism, pulling a local section back along a composite
amounts to pulling it back along the two morphisms in order. -/
theorem pullbackComp_inv_app_localPullback {X X' Y : Scheme.{u}} (f : X' ⟶ Y) (g : Y ⟶ X)
    (N : X.Modules) (U : X.Opens) (m : Γ(N, U)) :
    ((pullbackComp f g).inv.app N).app ((f ≫ g) ⁻¹ᵁ U) (localPullback (f ≫ g) N U m) =
      localPullback f ((pullback g).obj N) (g ⁻¹ᵁ U) (localPullback g N U m) := by
  have h := unit_conjugateEquiv
    ((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f))
    (pullbackPushforwardAdjunction (f ≫ g)) (pullbackComp f g).inv N
  rw [conjugateEquiv_pullbackComp_inv] at h
  have e := congrArg (fun t ↦ Hom.app t U) h
  simp only [Hom.comp_app, Adjunction.comp_unit_app, pushforward_map_app,
    pushforwardComp_hom_app_app] at e
  exact ConcreteCategory.congr_hom e.symm m

end AlgebraicGeometry.Scheme.Modules.PullSections
