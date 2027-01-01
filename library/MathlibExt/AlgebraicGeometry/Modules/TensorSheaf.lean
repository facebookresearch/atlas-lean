/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Modules.SheafifyStalk
public import MathlibExt.AlgebraicGeometry.Modules.UnitStalk
public import MathlibExt.AlgebraicGeometry.Modules.ExteriorPower
public import MathlibExt.Algebra.Category.ModuleCat.Presheaf.PowerStalk
public import MathlibExt.LinearAlgebra.TensorPower.Contraction

/-!
# Sheafified tensor powers

On a scheme the tensor powers of a module sheaf carry a projection
to the exterior powers. A map from the module to the unit sheaf
acts on tensor powers by contraction. Both constructions induce
the corresponding linear maps on stalks.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

open CategoryTheory Opposite TopologicalSpace PiTensorProduct
open _root_.PresheafOfModules

universe u

variable {X : Scheme.{u}} (M : X.Modules) (n : ℕ) (x : X)

local notation "𝒪" => SheafOfModules.unit X.ringCatSheaf
local notation "adj" => SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property

/-- Sheafify the sectionwise tensor power of a module sheaf. -/
def tensorSheaf : X.Modules :=
  (sheafify X).obj (tensorPower (R := X.presheaf) n M.val)

/-- The morphism to the exterior power obtained by sheafifying
`PresheafOfModules.wedgeProjection`. -/
def tensorProjection : tensorSheaf M n ⟶ (exteriorPower X n).obj M :=
  (sheafify X).map (wedgeProjection (R := X.presheaf) n M.val)

/-- The augmentation to the unit module in degree zero induced
by `TensorPower.zeroEquiv` on sections. -/
def tensorAug : tensorSheaf M 0 ⟶ (𝒪) :=
  ((adj).homEquiv _ (𝒪)).symm (tensorPowerDesc (R := X.presheaf) 0 M.val
    (fun U => (TensorPower.zeroEquiv (X.presheaf.obj U) (M.val.obj U)).toLinearMap) (by
      intro U V f a
      change (TensorPower.zeroEquiv _ _) _ =
        X.presheaf.map f ((TensorPower.zeroEquiv _ _) _)
      erw [TensorPower.zeroEquiv, TensorPower.zeroEquiv,
        isEmptyEquiv_apply_tprod, isEmptyEquiv_apply_tprod, map_one]))

variable {M}

/-- Contraction of the first tensor factor of sections by a
presheaf morphism to the unit. -/
def tensorContractPresheaf {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
    {P : _root_.PresheafOfModules.{u} (R ⋙ forget₂ _ _)}
    (f : P ⟶ _root_.PresheafOfModules.unit (R ⋙ forget₂ _ _)) :
    tensorPower (n + 1) P ⟶ tensorPower n P :=
  let l (U : Cᵒᵖ) : P.obj U →ₗ[R.obj U] R.obj U := (f.app U).hom
  tensorPowerDesc (n + 1) P (P := tensorPower n P)
    (fun U => TensorPower.contract (l U) n) (by
      intro U V g a
      have h := (tensorPower n P).map_smul g (l U (a 0)) (tprod (R.obj U) (Fin.tail a))
      refine (TensorPower.contract_tprod (l V) n _).trans ?_
      refine Eq.trans ?_ (congrArg ((tensorPower n P).map g)
        (TensorPower.contract_tprod (l U) n a).symm)
      refine Eq.trans ?_ h.symm
      have he : l V (P.map g (a 0)) = R.map g (l U (a 0)) := naturality_apply f g (a 0)
      exact congrArg₂ (fun (r : R.obj V) (t : TensorPower (R.obj V) n (P.obj V)) => r • t)
        he (tensorPower_map_tprod n P g (Fin.tail a)).symm)

/-- Sheafify contraction of the first tensor factor by a morphism to the unit. -/
def tensorContract (l : M ⟶ (𝒪)) : tensorSheaf M (n + 1) ⟶ tensorSheaf M n :=
  (sheafify X).map (tensorContractPresheaf n (R := X.presheaf) (P := M.val) l.val)

variable (M)

/-- The tensor power of a stalk identifies with the stalk of the
tensor power, by `PresheafOfModules.exists_tensorStalkEquiv` and
`sheafifyStalkEquiv`. -/
def tensorSheafStalk : TensorPower (X.presheaf.stalk x) n ((stalk x).obj M) ≃ₗ[X.presheaf.stalk x]
    (stalk x).obj (tensorSheaf M n) :=
  (M.val.exists_tensorStalkEquiv (R := X.presheaf) x n).choose.symm.trans
    (sheafifyStalkEquiv x (tensorPower (R := X.presheaf) n M.val))

/-- The exterior power of a stalk identifies with the stalk of the
exterior power, by `PresheafOfModules.exists_exteriorStalkEquiv`
and `sheafifyStalkEquiv`. -/
def exteriorSheafStalk :
    ⋀[↑(X.presheaf.stalk x)]^n ↑((stalk x).obj M) ≃ₗ[X.presheaf.stalk x]
      (stalk x).obj ((exteriorPower X n).obj M) :=
  (M.val.exists_exteriorStalkEquiv (R := X.presheaf) x n).choose.symm.trans
    (sheafifyStalkEquiv x (extPow (O := X.presheaf) n M.val))

/-- On a tuple of germs the tensor equivalence sheafifies the
germ of the pure tensor, by `PresheafOfModules.exists_tensorStalkEquiv`. -/
theorem tensorSheafStalk_tprod (U : X.Opens) (h : x ∈ U) (a : Fin n → M.val.obj (op U)) :
    tensorSheafStalk M n x (tprod (X.presheaf.stalk x) (fun i => M.val.germₛₗ x U h (a i))) =
      sheafifyStalkEquiv x (tensorPower n M.val)
        ((tensorPower n M.val).germₛₗ x U h (tprod (X.presheaf.obj (op U)) a)) := by
  unfold tensorSheafStalk
  erw [LinearEquiv.trans_apply, ← (M.val.exists_tensorStalkEquiv
    (R := X.presheaf) x n).choose_spec U h a, LinearEquiv.symm_apply_apply]
  rfl

/-- Equality on sheafified germs of pure tensors suffices to
identify a map on the tensor power of a stalk with one on the
stalk of the tensor power. Use `LinearMap.ext_on_range` and
`TopCat.Presheaf.exists_le_germ_tuple`. -/
theorem tensorSheafStalk_ext {N : Type*} [AddCommGroup N] [Module ↑(X.presheaf.stalk x) N]
    (f : (stalk x).obj (tensorSheaf M n) →ₗ[X.presheaf.stalk x] N)
    (g : TensorPower (X.presheaf.stalk x) n ((stalk x).obj M) →ₗ[X.presheaf.stalk x] N)
    (h : ∀ (U : X.Opens) (u : x ∈ U) (a : Fin n → M.val.obj (op U)),
      f (sheafifyStalkEquiv x (tensorPower n M.val)
        ((tensorPower n M.val).germₛₗ x U u (tprod (X.presheaf.obj (op U)) a))) =
          g (tprod (X.presheaf.stalk x) (fun i => M.val.germₛₗ x U u (a i))))
    (z : TensorPower (X.presheaf.stalk x) n ((stalk x).obj M)) :
    f (tensorSheafStalk M n x z) = g z := by
  suffices f.comp (tensorSheafStalk M n x).toLinearMap = g from LinearMap.congr_fun this z
  refine LinearMap.ext_on_range span_tprod_eq_top fun v => ?_
  obtain ⟨U, _, u, a, ha⟩ := TopCat.Presheaf.exists_le_germ_tuple M.val.presheaf x v
    (Opens.mem_top x)
  change Fin n → M.val.obj (op U) at a
  have hv : v = fun i => M.val.germₛₗ x U u (a i) := funext fun i => (ha i).symm
  rw [hv, LinearMap.comp_apply, LinearEquiv.coe_coe, tensorSheafStalk_tprod]
  exact h U u a

/-- The sheafified exterior projection induces the exterior
projection of stalks, by `TensorPower.exteriorProjection_tprod`
and the germ formulas for the two powers. -/
theorem tensorProjection_stalk (z : TensorPower (X.presheaf.stalk x) n ((stalk x).obj M)) :
    (stalk x).map (tensorProjection M n) (tensorSheafStalk M n x z) =
      exteriorSheafStalk M n x (TensorPower.exteriorProjection _ _ n z) := by
  refine tensorSheafStalk_ext M n x ((stalk x).map (tensorProjection M n)).hom
    ((exteriorSheafStalk M n x).toLinearMap.comp (TensorPower.exteriorProjection _ _ n)) ?_ z
  intro U u a
  refine (sheafifyStalkEquiv_map x (wedgeProjection (R := X.presheaf) n M.val)
    U u (tprod (X.presheaf.obj (op U)) a)).trans ?_
  let e := (M.val.exists_exteriorStalkEquiv (R := X.presheaf) x n).choose
  refine Eq.trans ?_ (congrArg (exteriorSheafStalk M n x)
    (TensorPower.exteriorProjection_tprod (X.presheaf.stalk x) _ n
      (fun i => M.val.germₛₗ (R := X.presheaf) x U u (a i))).symm)
  apply congrArg (sheafifyStalkEquiv x (extPow (O := X.presheaf) n M.val))
  apply e.eq_symm_apply.mpr
  refine Eq.trans (congrArg (fun w => e ((extPow (O := X.presheaf) n M.val).germₛₗ x U u w))
    (TensorPower.exteriorProjection_tprod (X.presheaf.obj (op U)) _ n a)) ?_
  exact (M.val.exists_exteriorStalkEquiv (R := X.presheaf) x n).choose_spec U u a

/-- The augmentation induces the identification with the local
ring on stalks, by `sheafifyStalkEquiv_desc` and
`PiTensorProduct.isEmptyEquiv_apply_tprod`. -/
theorem tensorAug_stalk (z : TensorPower (X.presheaf.stalk x) 0 ((stalk x).obj M)) :
    (stalk x).map (tensorAug M) (tensorSheafStalk M 0 x z) =
      unitStalkEquiv x (TensorPower.zeroEquiv _ _ z) := by
  refine tensorSheafStalk_ext M 0 x ((stalk x).map (tensorAug M)).hom
    ((unitStalkEquiv x).toLinearMap.comp (TensorPower.zeroEquiv _ _).toLinearMap) ?_ z
  intro U u a
  refine (sheafifyStalkEquiv_desc x _ (tensorAug M) U u (tprod (X.presheaf.obj (op U)) a)).trans ?_
  unfold tensorAug
  rw [Equiv.apply_symm_apply]
  refine Eq.trans ?_ (congrArg (unitStalkEquiv x)
    (isEmptyEquiv_apply_tprod (Fin 0) (R := ↑(X.presheaf.stalk x))
      (fun i => M.val.germₛₗ (R := X.presheaf) x U u (a i))).symm)
  refine Eq.trans ?_ (congrArg (unitStalkEquiv x) (map_one (X.presheaf.germ U x u).hom))
  refine Eq.trans ?_ (toUnitStalk_germ x U u 1).symm
  exact congrArg (TopCat.Presheaf.germ (𝒪).val.presheaf U x u)
    (isEmptyEquiv_apply_tprod (Fin 0) (R := ↑(X.presheaf.obj (op U))) a)

variable {M}

/-- The local linear form given by taking the stalk of a
morphism to the unit and identifying the unit stalk with the local ring. -/
def stalkForm (l : M ⟶ (𝒪)) : (stalk x).obj M →ₗ[X.presheaf.stalk x] X.presheaf.stalk x :=
  (unitStalkEquiv x).symm.toLinearMap.comp ((stalk x).map l).hom

/-- Contraction on a tensor sheaf acts on stalks by contraction
with the local linear form. Apply `TensorPower.contract_tprod`
to a tuple lifted to a common neighborhood. -/
theorem tensorContract_stalk (l : M ⟶ (𝒪))
    (z : TensorPower (X.presheaf.stalk x) (n + 1) ((stalk x).obj M)) :
    (stalk x).map (tensorContract n l) (tensorSheafStalk M (n + 1) x z) =
      tensorSheafStalk M n x (TensorPower.contract (stalkForm x l) n z) := by
  refine tensorSheafStalk_ext M (n + 1) x ((stalk x).map (tensorContract n l)).hom
    ((tensorSheafStalk M n x).toLinearMap.comp (TensorPower.contract (stalkForm x l) n)) ?_ z
  intro U u a
  let P := tensorPower (R := X.presheaf) n M.val
  let b := tprod (X.presheaf.obj (op U)) (Fin.tail a)
  let t : M.val.obj (op U) →ₗ[X.presheaf.obj (op U)] X.presheaf.obj (op U) :=
    (l.val.app (op U)).hom
  let v := fun i => M.val.germₛₗ (R := X.presheaf) x U u (a i)
  have he : X.presheaf.germ U x u (t (a 0)) = stalkForm x l (v 0) := by
    apply (unitStalkEquiv x).eq_symm_apply.mpr
    exact (toUnitStalk_germ x U u _).trans
      (SheafOfModules.moduleStalk_map_germ X.sheaf x l U u (a 0)).symm
  refine (sheafifyStalkEquiv_map x (tensorContractPresheaf n (R := X.presheaf) l.val)
    U u (tprod (X.presheaf.obj (op U)) a)).trans ?_
  refine Eq.trans ?_ (congrArg (tensorSheafStalk M n x)
    (TensorPower.contract_tprod (stalkForm x l) n v).symm)
  refine Eq.trans (congrArg (fun w => sheafifyStalkEquiv x P (P.germₛₗ x U u w))
    (TensorPower.contract_tprod t n a)) ?_
  refine Eq.trans (congrArg (sheafifyStalkEquiv x P)
    (map_smulₛₗ (P.germₛₗ x U u) (t (a 0)) b)) ?_
  erw [_root_.map_smul, _root_.map_smul, ← he]
  exact congrArg (X.presheaf.germ U x u (t (a 0)) • ·)
    (tensorSheafStalk_tprod M n x U u (Fin.tail a)).symm

end AlgebraicGeometry.Scheme.Modules
