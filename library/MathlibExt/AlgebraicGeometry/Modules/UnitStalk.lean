/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Modules.StalkExactness
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-!
# Stalks of the unit module

The stalk of the unit module on a scheme is free on the germ of
one. For a closed immersion the map to the pushforward of the unit
module corresponds to the local ring map.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

open CategoryTheory TopologicalSpace Opposite
open TopCat.Presheaf (germ germ_res_apply germ_eq)

universe u

variable {X Y : Scheme.{u}} (x : X)

local notation "𝒪" => SheafOfModules.unit X.ringCatSheaf

/-- The linear map from a local ring to the unit module stalk
sending one to the germ of one, via `LinearMap.toSpanSingleton`. -/
def toUnitStalk : X.presheaf.stalk x →ₗ[X.presheaf.stalk x] (stalk x).obj (𝒪) :=
  LinearMap.toSpanSingleton _ _ (germ (𝒪).val.presheaf ⊤ x trivial (1 : X.presheaf.obj (op ⊤)))

/-- The germ of a ring section maps to the germ of the same
section of the unit module, by `PresheafOfModules.germ_smul`. -/
theorem toUnitStalk_germ (U : X.Opens) (h : x ∈ U) (r : X.presheaf.obj (op U)) :
    toUnitStalk x (X.presheaf.germ U x h r) = germ (𝒪).val.presheaf U x h r := by
  have e : germ (𝒪).val.presheaf ⊤ x trivial (1 : X.presheaf.obj (op ⊤)) =
      germ (𝒪).val.presheaf U x h (1 : X.presheaf.obj (op U)) := by
    have he := germ_res_apply (𝒪).val.presheaf (homOfLE (le_top : U ≤ ⊤)) x h
      (1 : X.presheaf.obj (op ⊤))
    change germ (𝒪).val.presheaf U x h (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op 1) = _ at he
    rw [map_one] at he
    exact he.symm
  rw [toUnitStalk]
  rw [e]
  exact (PresheafOfModules.germ_smul (R := X.presheaf) (𝒪).val x U h r
    (1 : X.presheaf.obj (op U))).symm.trans
    (congrArg (germ (𝒪).val.presheaf U x h) (mul_one r))

/-- The unit module stalk is linearly equivalent to the local
ring. The forward map sends one to the germ of one. -/
def unitStalkEquiv : X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] (stalk x).obj (𝒪) :=
  LinearEquiv.ofBijective (toUnitStalk x) (by
    constructor
    · intro a b e
      obtain ⟨U, h, r, rfl⟩ := X.presheaf.exists_germ_eq a
      obtain ⟨V, k, s, rfl⟩ := X.presheaf.exists_germ_eq b
      rw [toUnitStalk_germ, toUnitStalk_germ] at e
      obtain ⟨W, t, i, j, h⟩ := germ_eq (𝒪).val.presheaf x h k r s e
      rw [← X.presheaf.germ_res_apply i x t, ← X.presheaf.germ_res_apply j x t]
      exact congrArg (X.presheaf.germ W x t) h
    · intro m
      obtain ⟨U, h, r, rfl⟩ := TopCat.Presheaf.exists_germ_eq (𝒪).val.presheaf m
      exact ⟨_, toUnitStalk_germ x U h r⟩)

/-- For a closed immersion, the map on stalks induced by the map
of unit modules into the pushforward is the local ring map under
`unitStalkEquiv` and `pushforwardStalk`. -/
theorem unitStalk_pushforward (f : X ⟶ Y) [IsClosedImmersion f]
    (a : Y.presheaf.stalk (f x)) :
    (pushforwardStalk x f).hom.app (𝒪)
        ((stalk (f x)).map (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)
          (unitStalkEquiv (f x) a)) =
      unitStalkEquiv x ((f.stalkMap x) a) := by
  obtain ⟨U, h, r, rfl⟩ := Y.presheaf.exists_germ_eq a
  let g := SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  change (pushforwardStalk x f).hom.app (𝒪) ((stalk (f x)).map g
    (toUnitStalk (f x) (Y.presheaf.germ U (f x) h r))) =
    toUnitStalk x ((f.stalkMap x) (Y.presheaf.germ U (f x) h r))
  erw [toUnitStalk_germ, f.germ_stalkMap_apply, toUnitStalk_germ]
  exact (congrArg ((pushforwardStalk x f).hom.app (𝒪))
    (SheafOfModules.moduleStalk_map_germ Y.sheaf (f x) g U h r)).trans
    (SheafOfModules.pushStalkHom_germ f.base X.sheaf Y.sheaf f.toRingCatSheafHom x
      (f.stalkMap x).hom (fun U => f.germ_stalkMap_apply U x) (𝒪) U h _)

end AlgebraicGeometry.Scheme.Modules
