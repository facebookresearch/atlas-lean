/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Modules.StalkExactness
public import MathlibExt.Algebra.Category.ModuleCat.QuotientUnit

/-!
# The pullback unit at a closed immersion

On the closed image, the unit of pullback and pushforward is a
quotient by the stalk ideal. Consequently a map into a pushforward
that gives such quotients has invertible adjoint.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

open CategoryTheory

universe u

variable {X Y : Scheme.{u}} (x : X) (f : X ⟶ Y) [IsClosedImmersion f]

/-- At an image point of a closed immersion, the pullback unit on
any module sheaf induces a surjection with kernel the multiples by
the stalk ideal. Use `SheafOfModules.unit_pullStalk` and
`ModuleCat.surjective_ker_unit`. -/
theorem surjective_ker_pullback_unit (M : Y.Modules) :
    let a := (stalk (f x)).map ((pullbackPushforwardAdjunction f).unit.app M)
    Function.Surjective a ∧ LinearMap.ker a.hom = RingHom.ker (f.stalkMap x).hom • ⊤ := by
  let a := (stalk (f x)).map ((pullbackPushforwardAdjunction f).unit.app M)
  let b := (pushforwardStalk x f).hom.app ((pullback f).obj M) ≫
    (ModuleCat.restrictScalars (f.stalkMap x).hom).map ((pullbackStalk x f).hom.app M)
  let c := (ModuleCat.extendRestrictScalarsAdj (f.stalkMap x).hom).unit.app
    ((stalk (f x)).obj M)
  have h : a ≫ b = c :=
    SheafOfModules.unit_pullStalk f.base X.sheaf Y.sheaf f.toRingCatSheafHom x
      (f.stalkMap x).hom (fun U => f.germ_stalkMap_apply U x) M
  have hb : IsIso b := by unfold b; infer_instance
  have e := ModuleCat.surjective_ker_comp_iso c (inv b) _
    (ModuleCat.surjective_ker_unit _ (f.stalkMap_surjective x) _)
  rw [← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id] at e
  exact e

/-- A morphism into the direct image under a closed immersion induces
an isomorphism on pullback if its stalk maps at image points are
surjective with kernel precisely the multiples by the stalk ideal. -/
theorem isIso_adjoint_of_stalk_quotient {M : Y.Modules} {N : X.Modules}
    (g : M ⟶ (pushforward f).obj N)
    (h : ∀ x : X, Function.Surjective ((stalk (f x)).map g) ∧
      LinearMap.ker ((stalk (f x)).map g).hom = RingHom.ker (f.stalkMap x).hom • ⊤) :
    IsIso (((pullbackPushforwardAdjunction f).homEquiv M N).symm g) := by
  let adj := pullbackPushforwardAdjunction f
  let t := (adj.homEquiv M N).symm g
  have he : adj.unit.app M ≫ (pushforward f).map t = g :=
    (adj.homEquiv M N).apply_symm_apply g
  apply isIso_of_stalk t
  intro x
  let F := stalk (f x)
  have e : IsIso (F.map ((pushforward f).map t)) := by
    have hq := surjective_ker_pullback_unit x f M
    refine ModuleCat.isIso_of_surjective_ker_comp (F.map (adj.unit.app M)) _ hq.1 ?_ ?_
    · rw [← Functor.map_comp, he]
      exact (h x).1
    · rw [← Functor.map_comp, he]
      exact ((h x).2.trans hq.2.symm).le
  have ee : IsIso ((stalk x ⋙ ModuleCat.restrictScalars (f.stalkMap x).hom).map t) := by
    rw [← isIso_comp_left_iff ((pushforwardStalk x f).hom.app _),
      ← (pushforwardStalk x f).hom.naturality, isIso_comp_right_iff]
    exact e
  change IsIso ((ModuleCat.restrictScalars (f.stalkMap x).hom).map ((stalk x).map t)) at ee
  exact isIso_of_reflects_iso _ (ModuleCat.restrictScalars (f.stalkMap x).hom)

end AlgebraicGeometry.Scheme.Modules
