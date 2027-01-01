/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import MathlibExt.LinearAlgebra.TensorPower.Antisymmetrization
public import MathlibExt.Algebra.Category.ModuleCat.PresheafExteriorPowers

/-!
# Sectionwise tensor powers

A semilinear map induces a semilinear map on tensor powers over
the same ring map, also in degree zero. Apply this to the restriction
maps of a module presheaf. The exterior projection is then a morphism
of presheaves.
-/

@[expose] public noncomputable section

open CategoryTheory PiTensorProduct

universe u

namespace TensorPower

variable {R S M N : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module S N] {σ : R →+* S}

/-- The tensor power of a semilinear map, by `PiTensorProduct.lift`
with the action on the target restricted along the given ring map. -/
def mapₛₗ (n : ℕ) (f : M →ₛₗ[σ] N) : TensorPower R n M →ₛₗ[σ] TensorPower S n N :=
  let t : (Fin n → M) →ₘₛₗ[σ] TensorPower S n N :=
    (tprod S).compLinearMap fun _ => f
  letI := Module.compHom (TensorPower S n N) σ
  let g : (Fin n → M) →ₘₗ[R] TensorPower S n N :=
    { toFun := t
      map_update_add' := t.map_update_add
      map_update_smul' := t.map_update_smul }
  { toFun := lift g
    map_add' := (lift g).map_add
    map_smul' := (lift g).map_smul }

/-- The induced semilinear map sends pure tensors to pure tensors
of the images, by `PiTensorProduct.lift.tprod`. -/
theorem mapₛₗ_tprod (n : ℕ) (f : M →ₛₗ[σ] N) (a : Fin n → M) :
    mapₛₗ n f (tprod R a) = tprod S (fun i => f (a i)) := by
  let := Module.compHom (TensorPower S n N) σ
  unfold mapₛₗ
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [lift.tprod]
  rfl

end TensorPower

namespace PresheafOfModules

variable {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
  (n : ℕ) (M : PresheafOfModules.{u} (R ⋙ forget₂ _ _))

/-- The restriction map on sectionwise tensor powers, induced by
the semilinear restriction of sections. -/
def tensorRestrict {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    TensorPower (R.obj X) n (M.obj X) →ₛₗ[(R.map f).hom]
      TensorPower (R.obj Y) n (M.obj Y) :=
  TensorPower.mapₛₗ n (σ := (R.map f).hom) (M.restrictₛₗ f)

/-- The additive presheaf of tensor powers of sections of a
module presheaf over commutative rings. -/
def tensorPowerAb : Cᵒᵖ ⥤ Ab.{u} where
  obj X := AddCommGrpCat.of (TensorPower (R.obj X) n (M.obj X))
  map f := AddCommGrpCat.ofHom (tensorRestrict n M f).toAddMonoidHom
  map_id X := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)
    change tensorRestrict n M (𝟙 X) x = x
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r a =>
      rw [map_smulₛₗ, tensorRestrict, TensorPower.mapₛₗ_tprod]
      have h : (R.map (𝟙 X)).hom r = r := ConcreteCategory.congr_hom (R.map_id X) r
      rw [h]
      exact congrArg (fun b => r • tprod (R.obj X) b) (funext fun i =>
        ConcreteCategory.congr_hom (M.presheaf.map_id X) (a i))
    | add _ _ hx hy => rw [map_add, hx, hy]
  map_comp {X Y Z} f g := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)
    change tensorRestrict n M (f ≫ g) x = tensorRestrict n M g (tensorRestrict n M f x)
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r a =>
      simp only [map_smulₛₗ, tensorRestrict, TensorPower.mapₛₗ_tprod]
      have h : (R.map (f ≫ g)).hom r = (R.map g).hom ((R.map f).hom r) :=
        ConcreteCategory.congr_hom (R.map_comp f g) r
      rw [h]
      exact congrArg (fun b => (R.map g).hom ((R.map f).hom r) • tprod (R.obj Z) b)
        (funext fun i => M.map_comp_apply f g (a i))
    | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The module presheaf of tensor powers of sections, using the
degreewise action and semilinear tensor restrictions. -/
def tensorPower : PresheafOfModules.{u} (R ⋙ forget₂ _ _) :=
  letI (X : Cᵒᵖ) : Module ((R ⋙ forget₂ _ RingCat).obj X) ((tensorPowerAb n M).obj X) :=
    inferInstanceAs (Module (R.obj X) (TensorPower (R.obj X) n (M.obj X)))
  ofPresheaf (tensorPowerAb n M) fun {_ _} f r a => map_smulₛₗ (tensorRestrict n M f) r a

/-- Restriction of a pure tensor is the pure tensor of restrictions,
by `TensorPower.mapₛₗ_tprod`. -/
theorem tensorPower_map_tprod {X Y : Cᵒᵖ} (f : X ⟶ Y) (a : Fin n → M.obj X) :
    (tensorPower n M).map f (tprod (R.obj X) a) = tprod (R.obj Y) (fun i => M.map f (a i)) :=
  TensorPower.mapₛₗ_tprod n (σ := (R.map f).hom) (M.restrictₛₗ f) a

/-- Sectionwise linear maps on tensor powers compatible with restriction
on pure tensors give a morphism of presheaves, by `LinearMap.ext_on_range`
and `PiTensorProduct.span_tprod_eq_top`. -/
def tensorPowerDesc {P : PresheafOfModules.{u} (R ⋙ forget₂ _ _)}
    (g : ∀ X : Cᵒᵖ, TensorPower (R.obj X) n (M.obj X) →ₗ[R.obj X] P.obj X)
    (h : ∀ {X Y : Cᵒᵖ} (f : X ⟶ Y) (a : Fin n → M.obj X),
      g Y (tprod (R.obj Y) (fun i => M.map f (a i))) =
        P.map f (g X (tprod (R.obj X) a))) : tensorPower n M ⟶ P where
  app X := ModuleCat.ofHom (X := (tensorPower n M).obj X) (Y := P.obj X) (g X)
  naturality {X Y} f := by
    let v : P.obj X →ₛₗ[(R.map f).hom] P.obj Y := P.restrictₛₗ f
    have e : (g Y).comp (tensorRestrict n M f) = v.comp (g X) := by
      apply LinearMap.ext_on_range PiTensorProduct.span_tprod_eq_top
      intro a
      rw [LinearMap.comp_apply, tensorRestrict, TensorPower.mapₛₗ_tprod]
      exact h f a
    exact ModuleCat.hom_ext (LinearMap.ext fun x => LinearMap.congr_fun e x)

/-- The morphism from the sectionwise tensor power to the sectionwise
exterior power given by `TensorPower.exteriorProjection`. -/
def wedgeProjection : tensorPower n M ⟶ extPow n M :=
  tensorPowerDesc n M (fun X => TensorPower.exteriorProjection (R.obj X) (M.obj X) n) (by
    intro X Y f a
    erw [TensorPower.exteriorProjection_tprod, TensorPower.exteriorProjection_tprod]
    exact (extPow_map_ιMulti n M f a).symm)

end PresheafOfModules
