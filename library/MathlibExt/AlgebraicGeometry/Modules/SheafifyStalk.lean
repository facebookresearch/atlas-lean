/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Modules.StalkExactness
public import Mathlib.Topology.Sheaves.Sheafify
public import MathlibExt.AlgebraicGeometry.Modules.Monoidal
public import MathlibExt.Algebra.Category.ModuleCat.Presheaf.MultilinearStalk

/-!
# Sheafification preserves module stalks

On a scheme, the sheafification map induces a linear equivalence
of stalks. It intertwines the maps on stalks induced by a morphism
of module presheaves and its sheafification.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

open CategoryTheory Opposite TopologicalSpace
open TopCat.Presheaf (germ germ_res_apply exists_germ_eq stalkFunctor stalkFunctor_map_germ_apply)

universe u

variable {X : Scheme.{u}} (x : X) (P : X.PresheafOfModules)

local notation "adj" => SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property

/-- Sheafification of a module presheaf induces a linear equivalence
of stalks, by `TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso`
and `PresheafOfModules.germ_smul`. -/
def sheafifyStalkEquiv : ↑(TopCat.Presheaf.stalk P.presheaf x) ≃ₗ[X.presheaf.stalk x]
    (stalk x).obj ((sheafify X).obj P) := by
  let g := toSheafify (Opens.grothendieckTopology X) P.presheaf
  let Q := ((sheafify X).obj P).val
  let v : TopCat.Presheaf.stalk P.presheaf x ⟶ TopCat.Presheaf.stalk Q.presheaf x :=
    (stalkFunctor Ab.{u} x).map g
  let t (U : X.Opens) (h : x ∈ U) := (Q.germₛₗ x U h).comp (((adj).unit.app P).app (op U)).hom
  have ht (U : X.Opens) (h : x ∈ U) (a : P.obj (op U)) :
      v (germ P.presheaf U x h a) = t U h a := stalkFunctor_map_germ_apply U x h g a
  have h : IsIso v := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x _ P.presheaf
  let z : ↑(TopCat.Presheaf.stalk P.presheaf x) →ₗ[X.presheaf.stalk x]
      ↑(TopCat.Presheaf.stalk Q.presheaf x) :=
    { v.hom with
      map_smul' := fun r m => by
        change v (r • m) = r • v m
        obtain ⟨U, u, r, rfl⟩ := X.presheaf.exists_germ_eq r
        obtain ⟨V, i, k, a, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq P.presheaf m u
        erw [← X.presheaf.germ_res_apply (homOfLE i) x k r,
          ← PresheafOfModules.germ_smul (R := X.presheaf) P, ht, ht, map_smulₛₗ]
        rfl }
  exact LinearEquiv.ofBijective z (ConcreteCategory.bijective_of_isIso v)

/-- At a germ, the sheafification equivalence applies the
sheafification unit on its representative. This is
`TopCat.Presheaf.stalkFunctor_map_germ_apply`. -/
theorem sheafifyStalkEquiv_germ (U : X.Opens) (h : x ∈ U) (a : P.obj (op U)) :
    sheafifyStalkEquiv x P (P.germₛₗ x U h a) =
      ((sheafify X).obj P).val.germₛₗ x U h (((adj).unit.app P).app (op U) a) :=
  stalkFunctor_map_germ_apply U x h (toSheafify (Opens.grothendieckTopology X) P.presheaf) a

/-- The sheafification equivalence intertwines a presheaf map and
its sheafification on germs, by naturality of the sheafification unit. -/
theorem sheafifyStalkEquiv_map {P Q : X.PresheafOfModules} (f : P ⟶ Q)
    (U : X.Opens) (h : x ∈ U) (a : P.obj (op U)) :
    (stalk x).map ((sheafify X).map f) (sheafifyStalkEquiv x P (P.germₛₗ x U h a)) =
      sheafifyStalkEquiv x Q (Q.germₛₗ x U h (f.app (op U) a)) := by
  erw [sheafifyStalkEquiv_germ, sheafifyStalkEquiv_germ]
  have e := congrArg (fun t => t.app (op U) a) ((adj).unit.naturality f)
  exact (SheafOfModules.moduleStalk_map_germ X.sheaf x ((sheafify X).map f) U h _).trans
    (congrArg (germ ((sheafify X).obj Q).val.presheaf U x h) e.symm)

/-- A morphism out of a sheafified module presheaf acts on germs
by its adjoint, using `Adjunction.homEquiv_unit`. -/
theorem sheafifyStalkEquiv_desc {N : X.Modules} (f : (sheafify X).obj P ⟶ N)
    (U : X.Opens) (h : x ∈ U) (a : P.obj (op U)) :
    (stalk x).map f (sheafifyStalkEquiv x P (P.germₛₗ x U h a)) =
      N.val.germₛₗ x U h ((((adj).homEquiv P N) f).app (op U) a) := by
  erw [sheafifyStalkEquiv_germ, Adjunction.homEquiv_unit]
  exact SheafOfModules.moduleStalk_map_germ X.sheaf x f U h _

end AlgebraicGeometry.Scheme.Modules
