/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Modules.UnitStalk
public import MathlibExt.Algebra.Category.ModuleCat.QuotientUnit
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Free stalks of locally free modules

Use the equivalence between sheaves of modules on the slice at an
open and modules on the open subscheme. The stalk there, restricted
along the isomorphism of local rings, recovers the original stalk.
It takes free sheaves to free modules since it preserves coproducts.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

open CategoryTheory TopologicalSpace

universe u

variable {X : Scheme.{u}} (U : X.Opens) (y : (U : Scheme.{u}))

/-- Take the stalk of a module on the slice site at an open,
viewed as a module over the original scheme's stalk. -/
abbrev overStalk : SheafOfModules.{u} (X.ringCatSheaf.over U) ⥤
    ModuleCat.{u} (X.presheaf.stalk (U.ι y)) :=
  (overEquiv U).functor ⋙ stalk y ⋙ ModuleCat.restrictScalars (U.ι.stalkMap y).hom

/-- The stalk on an open of the restriction to the slice site
recovers the original stalk. Compare via `overFunctorEquiv`,
`restrictFunctorIsoPullback`, and `pullbackStalk`. -/
def overStalkIso (M : X.Modules) :
    (overStalk U y).obj (SheafOfModules.over (R := X.ringCatSheaf) M U) ≅
      (stalk (U.ι y)).obj M := by
  let ρ := (U.ι.stalkMap y).hom
  let a := ((overFunctorEquiv U).app M ≪≫ (restrictFunctorIsoPullback U.ι).app M)
  let T := (stalk (U.ι y)).obj M
  have hρ : Function.Bijective ρ := ConcreteCategory.bijective_of_isIso (U.ι.stalkMap y)
  have h : IsIso ((ModuleCat.extendRestrictScalarsAdj ρ).unit.app T) := by
    obtain ⟨hs, hk⟩ := ModuleCat.surjective_ker_unit ρ hρ.2 T
    rw [(RingHom.injective_iff_ker_eq_bot ρ).mp hρ.1, Submodule.bot_smul] at hk
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ⟨LinearMap.ker_eq_bot.mp hk, hs⟩
  exact (ModuleCat.restrictScalars ρ).mapIso
    ((stalk y).mapIso a ≪≫ (pullbackStalk y U.ι).app M) ≪≫
      (asIso ((ModuleCat.extendRestrictScalarsAdj ρ).unit.app T)).symm

open Limits

/-- On the slice at an open, taking stalks sends a free sheaf to
the module of finitely supported families on the same index set.
Use `PreservesCoproduct.iso` and `ModuleCat.finsuppCoconeIsColimit`. -/
def freeOverStalkIso (I : Type u) :
    (overStalk U y).obj (SheafOfModules.free I) ≅ ModuleCat.of (X.presheaf.stalk (U.ι y))
      (I →₀ X.presheaf.stalk (U.ι y)) := by
  let R := X.presheaf.stalk (U.ι y)
  let O := SheafOfModules.unit (X.ringCatSheaf.over U)
  let e : (overStalk U y).obj O ≅ ModuleCat.of R R :=
    overStalkIso U y (SheafOfModules.unit X.ringCatSheaf) ≪≫
      (unitStalkEquiv (U.ι y)).symm.toModuleIso
  exact PreservesCoproduct.iso (overStalk U y) (fun _ : I => O) ≪≫
    Sigma.mapIso (fun _ => e) ≪≫ colimit.isoColimitCocone
      ⟨_, ModuleCat.finsuppCoconeIsColimit R R I⟩

variable (M : X.Modules) (x : X)

/-- The stalk of a locally free module on a scheme is free.
Use `freeOverStalkIso` on a member of a trivializing cover. -/
theorem free_stalk (h : SheafOfModules.IsLocallyFree (R := X.ringCatSheaf) M) :
    Module.Free (X.presheaf.stalk x) ((stalk x).obj M) := by
  obtain ⟨q, hq⟩ := h.exists_isLocallyFreeData
  obtain ⟨i, hi⟩ := ((Opens.coversTop_iff X _).mp q.coversTop).exists_mem x
  let y : (q.X i : Scheme) := ⟨x, hi⟩
  have := hq.isIso i
  let e := (freeOverStalkIso (q.X i) y (q.generators i).I).symm ≪≫
    (overStalk (q.X i) y).mapIso (asIso (q.generators i).π) ≪≫ overStalkIso (q.X i) y M
  have hfree := Module.Free.of_equiv e.toLinearEquiv
  exact hfree

/-- The stalk of a finite type module on a scheme is finitely
generated. Apply `Module.Finite.of_surjective` to a finite free
module using `freeOverStalkIso`. -/
theorem finite_stalk (h : SheafOfModules.IsFiniteType (R := X.ringCatSheaf) M) :
    Module.Finite (X.presheaf.stalk x) ((stalk x).obj M) := by
  obtain ⟨q, hq⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData
    (R := X.ringCatSheaf) M
  obtain ⟨i, hi⟩ := ((Opens.coversTop_iff X _).mp q.coversTop).exists_mem x
  let y : (q.X i : Scheme) := ⟨x, hi⟩
  have := hq.isFiniteType i
  let g := (freeOverStalkIso (q.X i) y (q.generators i).I).inv ≫
    (overStalk (q.X i) y).map (q.generators i).π ≫ (overStalkIso (q.X i) y M).hom
  have hg : Epi g := by unfold g; infer_instance
  exact Module.Finite.of_surjective g.hom ((ModuleCat.epi_iff_surjective g).mp hg)

end AlgebraicGeometry.Scheme.Modules
