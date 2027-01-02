/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RationalFunctionModules
public import MathlibExt.AlgebraicGeometry.Modules.SectionsVanishingAtAllOrders
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Injectivity of the rational-function sheaf

A functional on the generic stalk of a module over an integral scheme acts on
sections over every nonempty open. All maps into the rational-function sheaf
arise this way. A monomorphism induces an injection of generic stalks, so
linear extension gives the injective lifting property.
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open MathlibExt.AlgebraicGeometry.RationalFunctionModules

noncomputable section

namespace MathlibExt.AlgebraicGeometry.CurvePrincipalParts

universe u

variable {X : Scheme.{u}} {M N : X.Modules} {U V : X.Opens}

/-- The stalk map of a module sheaf morphism, linear over the local ring by
`Scheme.Modules.germ_smul`. -/
@[expose] public def stalkLinear (f : M ⟶ N) (x : X) :
    M.presheaf.stalk x →ₗ[X.presheaf.stalk x] N.presheaf.stalk x where
  toFun := (TopCat.Presheaf.stalkFunctor Ab x).map f.mapPresheaf
  map_add' := map_add _
  map_smul' r m := by
    obtain ⟨V, hv, a, rfl⟩ := X.presheaf.exists_germ_eq r
    obtain ⟨W, i, hw, s, rfl⟩ := M.presheaf.exists_le_germ_eq m hv
    rw [← X.presheaf.germ_res_apply (homOfLE i) x hw a, ← Scheme.Modules.germ_smul]
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, TopCat.Presheaf.stalkFunctor_map_germ_apply]
    simp only [Scheme.Modules.mapPresheaf_app, unop_op, Scheme.Modules.Hom.app_smul,
      Scheme.Modules.germ_smul, RingHom.id_apply]

/-- The linear stalk map on a germ is computed on a representative by
`TopCat.Presheaf.stalkFunctor_map_germ_apply`. -/
public theorem stalkLinear_germ (f : M ⟶ N) {x : X} (hx : x ∈ U) (s : Γ(M, U)) :
    stalkLinear f x (M.presheaf.germ U x hx s) = N.presheaf.germ U x hx (f.app U s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx f.mapPresheaf s

/-- Evaluation on any open of a scheme preserves monomorphisms of module sheaves
by `NatTrans.mono_iff_mono_app`. -/
public theorem app_injective (f : M ⟶ N) [Mono f] (U : X.Opens) :
    Function.Injective (f.app U) := by
  apply (AddCommGrpCat.mono_iff_injective _).mp
  exact (NatTrans.mono_iff_mono_app f.mapPresheaf).mp
    ((Scheme.Modules.toPresheaf X).map_mono f) (op U)

/-- A monomorphism of module sheaves induces an injection on each stalk by
`TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective`. -/
public theorem stalkLinear_injective (f : M ⟶ N) [Mono f] (x : X) :
    Function.Injective (stalkLinear f x) :=
  TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective
    (f := f.mapPresheaf) (app_injective f) x

variable [IsIntegral X]

/-- View a rational function on an integral scheme as a global section using
`rationalFunctionsEquiv` on the whole scheme. -/
@[expose] public def rationalSection (X : Scheme.{u}) [IsIntegral X] :
    X.functionField ≃ₗ[Γ(X, ⊤)] Γ(rationalFunctions X, ⊤) :=
  (rationalFunctionsEquiv ⊤).symm

/-- The germ at any point of a rational section is determined by its function field value. -/
private theorem germ_rational {x : X} (hx : x ∈ U) [Nonempty U] (s : Γ(rationalFunctions X, U)) :
    (rationalFunctions X).presheaf.germ U x hx s =
      (rationalFunctions X).presheaf.germ ⊤ x trivial
        (rationalSection X (rationalFunctionsEquiv U s)) := by
  rw [← (rationalFunctions X).presheaf.germ_res_apply (homOfLE le_top) x hx]
  congr 1
  apply (rationalFunctionsEquiv U).injective
  rw [rationalFunctionsEquiv_map, rationalSection, LinearEquiv.apply_symm_apply]

/-- On an integral scheme each germ of the rational sheaf comes from a unique
rational function by restriction compatibility `rationalFunctionsEquiv_map`. -/
public theorem rational_bijective (x : X) :
    Function.Bijective (fun z => (rationalFunctions X).presheaf.germ ⊤ x trivial
      (rationalSection X z)) := by
  constructor
  · intro z w h
    obtain ⟨W, hw, i, j, h'⟩ := (rationalFunctions X).presheaf.germ_eq x
      (show x ∈ (⊤ : X.Opens) from trivial) (show x ∈ (⊤ : X.Opens) from trivial)
      (rationalSection X z) (rationalSection X w) h
    let : Nonempty W := ⟨⟨x, hw⟩⟩
    simpa [rationalSection] using congrArg (rationalFunctionsEquiv W) h'
  · intro v
    obtain ⟨W, hw, s, rfl⟩ := (rationalFunctions X).presheaf.exists_germ_eq v
    let : Nonempty W := ⟨⟨x, hw⟩⟩
    exact ⟨rationalFunctionsEquiv W s, (germ_rational hw s).symm⟩

/-- On an integral scheme the rational sheaf has stalk the function field
over each local ring. The map
sends a rational function to the germ of the associated global section. -/
@[expose] public def rationalStalk (x : X) :
    X.functionField ≃ₗ[X.presheaf.stalk x] (rationalFunctions X).presheaf.stalk x :=
  LinearEquiv.ofBijective
    { toFun := fun z => (rationalFunctions X).presheaf.germ ⊤ x trivial (rationalSection X z)
      map_add' := by intros; simp
      map_smul' := by
        intro r z
        obtain ⟨W, hw, a, rfl⟩ := X.presheaf.exists_germ_eq r
        let : Nonempty W := ⟨⟨x, hw⟩⟩
        let t := (rationalFunctionsEquiv W).symm z
        have ht : rationalFunctionsEquiv W t = z := LinearEquiv.apply_symm_apply _ _
        simpa only [germ_rational hw, map_smul, ht, germ_smul_functionField hw, RingHom.id_apply]
          using Scheme.Modules.germ_smul (rationalFunctions X) x W hw a t }
    (rational_bijective x)

/-- A rational germ on an integral scheme is computed by the section equivalence
on a nonempty open. -/
public theorem rationalStalk_apply [Nonempty U] {x : X} (hx : x ∈ U)
    (s : Γ(rationalFunctions X, U)) :
    rationalStalk x (rationalFunctionsEquiv U s) =
      (rationalFunctions X).presheaf.germ U x hx s :=
  (germ_rational hx s).symm

/-- The equivalence `rationalStalk` at the generic point, as vector spaces. -/
@[expose] public def genericEquiv (X : Scheme.{u}) [IsIntegral X] :
    X.functionField ≃ₗ[X.functionField] (rationalFunctions X).presheaf.stalk (genericPoint X) :=
  LinearEquiv.ofBijective {
    toFun := fun z => rationalStalk (genericPoint X) z
    map_add' := fun r z => map_add (rationalStalk (genericPoint X)) r z
    map_smul' := by
      intro r z
      obtain ⟨W, hw, a, rfl⟩ := X.presheaf.exists_germ_eq (x := genericPoint X) r
      let : Nonempty W := ⟨⟨_, hw⟩⟩
      let t := (rationalFunctionsEquiv W).symm z
      have ht : rationalFunctionsEquiv W t = z := LinearEquiv.apply_symm_apply _ _
      have he := Scheme.Modules.germ_smul (rationalFunctions X) _ W hw a t
      rw [germ_rational hw, germ_rational hw t, map_smul, ht] at he
      exact he }
    (rational_bijective _)

private def sectionMap (φ : M.presheaf.stalk (genericPoint X) →ₗ[X.functionField]
    X.functionField) (U : X.Opens) : Γ(M, U) →ₗ[Γ(X, U)] Γ(rationalFunctions X, U) := by
  classical
  exact if h : Nonempty U then
    (rationalFunctionsEquiv U).symm.toLinearMap.comp
      ({
        toFun := fun s => φ (M.presheaf.germ U _ (genericPoint_mem U) s)
        map_add' := by intros; simp
        map_smul' := by
          intro a s
          rw [Scheme.Modules.germ_smul, φ.map_smul]
          rfl } : Γ(M, U) →ₗ[Γ(X, U)] X.functionField)
  else 0

private theorem sectionMap_apply (φ : M.presheaf.stalk (genericPoint X) →ₗ[X.functionField]
    X.functionField) [Nonempty U] (s : Γ(M, U)) :
    rationalFunctionsEquiv U (sectionMap φ U s) =
      φ (M.presheaf.germ U _ (genericPoint_mem U) s) := by
  simp [sectionMap, ‹Nonempty U›]

/-- A linear functional on the generic stalk of a module on an integral scheme
induces a map into the sheaf of rational functions. -/
public def toRational (φ : M.presheaf.stalk (genericPoint X) →ₗ[X.functionField]
    X.functionField) : M ⟶ rationalFunctions X := by
  refine ⟨⟨fun U => ModuleCat.ofHom (R := Γ(X, U.unop))
    (X := Γ(M, U.unop)) (Y := Γ(rationalFunctions X, U.unop)) (sectionMap φ U.unop), ?_⟩⟩
  intro U V i
  ext s
  change sectionMap φ V.unop (M.presheaf.map i s) =
    (rationalFunctions X).presheaf.map i.unop.op (sectionMap φ U.unop s)
  apply TopCat.Presheaf.section_ext
    (⟨(rationalFunctions X).presheaf, (rationalFunctions X).isSheaf⟩ : TopCat.Sheaf Ab.{u} X)
  intro x hx
  let : Nonempty V.unop := ⟨⟨_, hx⟩⟩
  let : Nonempty U.unop := ⟨⟨_, i.unop.le hx⟩⟩
  congr 1
  apply (rationalFunctionsEquiv V.unop).injective
  rw [sectionMap_apply, rationalFunctionsEquiv_map i.unop, sectionMap_apply,
    TopCat.Presheaf.germ_res_apply' _ i]

/-- Over every nonempty open of an integral scheme, `toRational` applies the
functional to the generic germ. -/
public theorem toRational_apply (φ : M.presheaf.stalk (genericPoint X) →ₗ[X.functionField]
    X.functionField) [Nonempty U] (s : Γ(M, U)) :
    rationalFunctionsEquiv U ((toRational φ).app U s) =
      φ (M.presheaf.germ U _ (genericPoint_mem U) s) :=
  sectionMap_apply φ s

/-- On an integral scheme the sheaf of rational functions is injective. Extend the
generic-stalk functional along an injection using `LinearMap.exists_leftInverse_of_injective`. -/
public theorem rational_injective (X : Scheme.{u}) [IsIntegral X] :
    Injective (rationalFunctions X) := by
  constructor
  intro M N g f hf
  let η := genericPoint X
  let i : M.presheaf.stalk η →ₗ[X.functionField] N.presheaf.stalk η := stalkLinear f η
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (stalkLinear_injective f η))
  let φ := (genericEquiv X).symm.toLinearMap.comp ((stalkLinear g η).comp r)
  refine ⟨toRational φ, ?_⟩
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  apply TopCat.Presheaf.section_ext
    (⟨(rationalFunctions X).presheaf, (rationalFunctions X).isSheaf⟩ : TopCat.Sheaf Ab.{u} X)
  intro x hx
  let : Nonempty U := ⟨⟨_, hx⟩⟩
  congr 1
  apply (rationalFunctionsEquiv U).injective
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, toRational_apply,
    ← stalkLinear_germ]
  dsimp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe]
  change (genericEquiv X).symm (stalkLinear g η ((r.comp i) _)) = _
  rw [hr, LinearMap.id_apply, stalkLinear_germ]
  exact (genericEquiv X).symm_apply_eq.mpr (rationalStalk_apply (genericPoint_mem U) _).symm

end MathlibExt.AlgebraicGeometry.CurvePrincipalParts
