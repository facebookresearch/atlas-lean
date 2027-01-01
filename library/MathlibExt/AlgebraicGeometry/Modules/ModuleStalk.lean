/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Skyscraper

/-!
# Stalks of sheaves of modules

Over a commutative ringed space, the stalk of the underlying additive
presheaf carries a module structure over the stalk of the ring sheaf.
Maps on these stalks are linear, giving a functor with values in modules.
-/

@[expose] public noncomputable section

namespace SheafOfModules

open CategoryTheory Limits TopologicalSpace Opposite

universe u

variable {X : TopCat.{u}} (R : X.Sheaf CommRingCat.{u}) (x : X)

variable {M N : SheafOfModules.{u} ((sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj R)}

open TopCat.Presheaf

/-- The module attached to a stalk, using the action from
`PresheafOfModules.germ_smul`. -/
abbrev stalkModule
    (M : SheafOfModules.{u} ((sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj R)) :
    ModuleCat.{u} ↑(stalk R.obj x) :=
  ModuleCat.of _ ↑(stalk M.val.presheaf x)

/-- An additive map from a stalk is linear if compatible with scalar multiplication
on germs of sections over common neighborhoods, by `PresheafOfModules.germ_smul`. -/
lemma linear_on_germs {W : Type u} [AddCommGroup W] [Module ↑(stalk R.obj x) W]
    (g : ↑(stalk M.val.presheaf x) →+ W)
    (h : ∀ (U : Opens X) (hx : x ∈ U) (r : R.obj.obj (op U)) (s : M.val.obj (op U)),
      g (germ M.val.presheaf U x hx (r • s)) =
        germ R.obj U x hx r • g (germ M.val.presheaf U x hx s))
    (a : ↑(stalk R.obj x)) (m : ↑(stalk M.val.presheaf x)) : g (a • m) = a • g m := by
  obtain ⟨U, hx, r, rfl⟩ := exists_germ_eq R.obj a
  obtain ⟨V, hVU, hy, s, rfl⟩ := exists_le_germ_eq M.val.presheaf m hx
  erw [← germ_res_apply R.obj (homOfLE hVU) x hy r,
    ← PresheafOfModules.germ_smul (R := R.obj) M.val, h]

/-- The linear map of stalks induced by a morphism of module sheaves. -/
def stalkHom (f : M ⟶ N) : stalkModule R x M ⟶ stalkModule R x N :=
  let g : ↑(stalk M.val.presheaf x) →+ ↑(stalk N.val.presheaf x) :=
    ((stalkFunctor Ab.{u} x).map ((toSheaf _).map f).hom).hom
  ModuleCat.ofHom
    { g with
      map_smul' := linear_on_germs R x (M := M) g fun U hx r s => by
        have he (m : M.val.obj (op U)) :
            g (germ M.val.presheaf U x hx m) =
              germ N.val.presheaf U x hx (f.val.app (op U) m) :=
          stalkFunctor_map_germ_apply U x hx ((toSheaf _).map f).hom m
        rw [he, he]
        exact (congrArg (germ N.val.presheaf U x hx)
          ((f.val.app (op U)).hom.map_smul r s)).trans
            (PresheafOfModules.germ_smul N.val x U hx _ _) }

/-- Taking stalks as modules over the stalk of the ring sheaf. -/
def moduleStalk : SheafOfModules.{u} ((sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj R) ⥤
    ModuleCat.{u} ↑(stalk R.obj x) where
  obj := stalkModule R x
  map f := stalkHom R x f
  map_id M := by
    apply (forget₂ _ Ab).map_injective
    exact (toSheaf ((sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj R) ⋙
      TopCat.Sheaf.forget Ab.{u} X ⋙
      stalkFunctor Ab.{u} x).map_id M
  map_comp f g := by
    apply (forget₂ _ Ab).map_injective
    exact (toSheaf ((sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj R) ⋙
      TopCat.Sheaf.forget Ab.{u} X ⋙
      stalkFunctor Ab.{u} x).map_comp f g

/-- On germs the module stalk map applies the original morphism to a section,
by `TopCat.Presheaf.stalkFunctor_map_germ_apply`. -/
lemma moduleStalk_map_germ (f : M ⟶ N) (U : Opens X) (hx : x ∈ U) (s : M.val.obj (op U)) :
    (moduleStalk R x).map f (germ M.val.presheaf U x hx s) =
      germ N.val.presheaf U x hx (f.val.app (op U) s) :=
  stalkFunctor_map_germ_apply U x hx ((toSheaf _).map f).hom s

/-- For a sheaf of commutative rings `R` on `X`, taking stalks at `x` carries finite limits
of sheaves of `R`-modules to limits of modules over the stalk ring at `x`. -/
instance moduleStalk_preservesFiniteLimits : PreservesFiniteLimits (moduleStalk R x) := by
  let F := forget₂ (ModuleCat.{u} ↑(stalk R.obj x)) Ab
  have : PreservesFiniteLimits (moduleStalk R x ⋙ F) :=
    inferInstanceAs (PreservesFiniteLimits
      (toSheaf.{u} ((sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj R) ⋙
      TopCat.Sheaf.forget Ab.{u} X ⋙ stalkFunctor Ab.{u} x))
  exact preservesFiniteLimits_of_reflects_of_preserves _ F

/-- For a sheaf of commutative rings `R` on `X`, taking stalks at `x` preserves addition
of morphisms of sheaves of `R`-modules. -/
instance moduleStalk_additive : (moduleStalk R x).Additive :=
  (moduleStalk R x).additive_of_preserves_binary_products

/-- A morphism of sheaves of modules is invertible if it is invertible
on all module stalks, by `TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso`. -/
theorem isIso_of_moduleStalk (f : M ⟶ N) (h : ∀ y : X, IsIso ((moduleStalk R y).map f)) :
    IsIso f := by
  have : IsIso ((toSheaf ((sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj R)).map f) := by
    apply (isIso_iff_stalkFunctor_map_iso _).mpr
    intro y
    exact (forget₂ _ Ab).map_isIso ((moduleStalk R y).map f)
  exact isIso_of_reflects_iso f (toSheaf ((sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj R))

end SheafOfModules
