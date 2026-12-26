/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.FieldTheory.Galois.IntermediateFieldProfiniteGalEquiv
public import MathlibExt.FieldTheory.Galois.UnitsContinuousModule

/-!
# Intermediate-field comparison of the original continuous units modules

The original units modules for `L / K` and `L / E` have different `ULift`
ranks when the field universes are independent. Their actual additive and
continuous integer-linear comparisons retain the same units of `L`.

After restricting the original `K` coefficient to the finite fixing subgroup,
we compare it to the `E` coefficient at the common universe, pulled back along
the actual Krull-topological fixing-subgroup equivalence. Only the `E`
coefficient parameter is enlarged; the original `K` coefficient is retained.
The original `E` coefficient has a separate explicit universe comparison.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u v w a

namespace GaloisUnits

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

/-- The compatible base-field inclusion, with the identity on the ambient field. -/
def intermediateFieldBaseChange (E : IntermediateField K L) : FieldMap K L E L where
  base := algebraMap K E
  extension := RingHom.id L
  comm := by ext x; rfl

/-- The genuine additive comparison of the two original one-copy unit carriers.
The target lift parameter is independent of the original source parameter. -/
def intermediateFieldUnitCarrierEquiv (E : IntermediateField K L) :
    Carrier.{u, v, w} K L ≃+ Carrier.{v, v, a} E L where
  toFun x := up.{v, v, a} E L (down.{u, v, w} K L x)
  invFun x := up.{u, v, w} K L (down.{v, v, a} E L x)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The same unit has the same value after the actual coefficient comparison. -/
@[simp]
theorem intermediateFieldUnitCarrierEquiv_up
    (E : IntermediateField K L) (x : Lˣ) :
    intermediateFieldUnitCarrierEquiv.{u, v, w, a} E (up.{u, v, w} K L x) =
      up.{v, v, a} E L x :=
  rfl

/-- The inverse keeps the original unit at its original source lift. -/
@[simp]
theorem intermediateFieldUnitCarrierEquiv_symm_up
    (E : IntermediateField K L) (x : Lˣ) :
    (intermediateFieldUnitCarrierEquiv.{u, v, w, a} E).symm
        (up.{v, v, a} E L x) = up.{u, v, w} K L x :=
  rfl

/-- The actual continuous integer-linear comparison before choosing a common universe. -/
def intermediateFieldUnitCarrierContinuousEquiv (E : IntermediateField K L) :
    Carrier.{u, v, w} K L ≃L[ℤ] Carrier.{v, v, a} E L where
  toLinearEquiv :=
    { __ := intermediateFieldUnitCarrierEquiv.{u, v, w, a} E
      map_smul' := fun n x =>
        map_zsmul (intermediateFieldUnitCarrierEquiv.{u, v, w, a} E) n x }
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

variable [IsGalois K L]

/-- The actual continuous base restriction agrees with the fixing-subgroup
inclusion after the original fixing-subgroup equivalence. -/
theorem intermediateFieldBaseChange_restrictContinuous_comp
    (E : IntermediateField K L) [FiniteDimensional K E] :
    (FieldMap.restrictContinuous (intermediateFieldBaseChange E)).comp
        (ContinuousMonoidHom.toContinuousMonoidHom E.fixingSubgroupContinuousMulEquiv) =
      (⟨E.fixingSubgroup.subtype, continuous_subtype_val⟩ :
        E.fixingSubgroup →ₜ* Gal(L/K)) := by
  ext sigma x
  have h := FieldMap.restrictHom_comm (intermediateFieldBaseChange E)
    (E.fixingSubgroupContinuousMulEquiv sigma) x
  exact h

/-- The original `K` units coefficient restricted to the actual fixing subgroup. -/
abbrev intermediateFieldRestrictedUnitModule
    (E : IntermediateField K L) :
    DiscreteAbelianAction.{v, max u (max v w)} E.fixingSubgroup :=
  (DiscreteAbelianAction.res
    (⟨E.fixingSubgroup.subtype, continuous_subtype_val⟩ :
      E.fixingSubgroup →ₜ* Gal(L/K))).obj (moduleObj.{u, v, w} K L)

/-- The `E` coefficient at the common universe, pulled back along the actual
continuous fixing-subgroup equivalence. Its original coefficient is related
by `universeContinuousEquiv.{v,v,w,max u w} E L`. -/
abbrev intermediateFieldPulledBackUnitModule
    (E : IntermediateField K L) [FiniteDimensional K E] :
    DiscreteAbelianAction.{v, max u (max v w)} E.fixingSubgroup :=
  (DiscreteAbelianAction.res
    (ContinuousMonoidHom.toContinuousMonoidHom E.fixingSubgroupContinuousMulEquiv)).obj
      (moduleObj.{v, v, max u w} E L)

/-- The carrier comparison is equivariant for the two actual original
Galois actions, with the same automorphism of the ambient field. -/
theorem intermediateFieldUnitCarrierEquiv_action
    (E : IntermediateField K L) [FiniteDimensional K E]
    (sigma : E.fixingSubgroup) (x : Carrier.{u, v, w} K L) :
    let tau : Gal(L/E) := E.fixingSubgroupContinuousMulEquiv sigma
    intermediateFieldUnitCarrierEquiv.{u, v, w, a} E (sigma.val • x) =
      tau • intermediateFieldUnitCarrierEquiv.{u, v, w, a} E x := by
  apply WithTopology.ext
  apply ULift.ext
  apply Units.ext
  exact (E.fixingSubgroupContinuousMulEquiv_apply sigma (down.{u, v, w} K L x).val).symm

/-- The actual discrete continuous coefficient isomorphism, with the original
`K` lift and the explicit common-universe `E` lift. -/
def intermediateFieldUnitModuleIso
    (E : IntermediateField K L) [FiniteDimensional K E] :
    intermediateFieldRestrictedUnitModule.{u, v, w} E ≅
      intermediateFieldPulledBackUnitModule.{u, v, w} E where
  hom := DiscreteAbelianAction.ofAddHom
    { __ := (intermediateFieldUnitCarrierEquiv.{u, v, w, max u w} E).toAddMonoidHom
      map_smul' := fun sigma x => by
        apply WithTopology.ext
        apply ULift.ext
        apply Units.ext
        exact (E.fixingSubgroupContinuousMulEquiv_apply sigma (down.{u, v, w} K L x).val).symm }
  inv := DiscreteAbelianAction.ofAddHom
    { __ := (intermediateFieldUnitCarrierEquiv.{u, v, w, max u w} E).symm.toAddMonoidHom
      map_smul' := fun sigma x => by
        apply WithTopology.ext
        apply ULift.ext
        apply Units.ext
        exact E.fixingSubgroupContinuousMulEquiv_apply sigma (down.{v, v, max u w} E L x).val }
  hom_inv_id := by
    apply (DiscreteAbelianAction.forget E.fixingSubgroup).map_injective
    ext x
    rfl
  inv_hom_id := by
    apply (DiscreteAbelianAction.forget E.fixingSubgroup).map_injective
    ext x
    rfl

/-- The coefficient isomorphism sends the original unit to the same unit. -/
theorem intermediateFieldUnitModuleIso_hom_up
    (E : IntermediateField K L) [FiniteDimensional K E] (x : Lˣ) :
    DiscreteAbelianAction.homToAdd (intermediateFieldUnitModuleIso.{u, v, w} E).hom
        (up.{u, v, w} K L x) = up.{v, v, max u w} E L x :=
  rfl

/-- Its inverse retains the same unit in the original `K` coefficient. -/
theorem intermediateFieldUnitModuleIso_inv_up
    (E : IntermediateField K L) [FiniteDimensional K E] (x : Lˣ) :
    DiscreteAbelianAction.homToAdd (intermediateFieldUnitModuleIso.{u, v, w} E).inv
        (up.{v, v, max u w} E L x) = up.{u, v, w} K L x :=
  rfl

/-- Every source vector keeps its original underlying unit. -/
theorem intermediateFieldUnitModuleIso_hom_down
    (E : IntermediateField K L) [FiniteDimensional K E]
    (x : Carrier.{u, v, w} K L) :
    down.{v, v, max u w} E L
        (DiscreteAbelianAction.homToAdd (intermediateFieldUnitModuleIso.{u, v, w} E).hom x) =
      down.{u, v, w} K L x :=
  rfl

/-- Every target vector keeps its original underlying unit under the inverse. -/
theorem intermediateFieldUnitModuleIso_inv_down
    (E : IntermediateField K L) [FiniteDimensional K E]
    (x : Carrier.{v, v, max u w} E L) :
    down.{u, v, w} K L
        (DiscreteAbelianAction.homToAdd (intermediateFieldUnitModuleIso.{u, v, w} E).inv x) =
      down.{v, v, max u w} E L x :=
  rfl

/-- The stored forward and inverse coefficient arrows are both continuous. -/
theorem intermediateFieldUnitModuleIso_continuous
    (E : IntermediateField K L) [FiniteDimensional K E] :
    Continuous (DiscreteAbelianAction.homToAdd
        (intermediateFieldUnitModuleIso.{u, v, w} E).hom) ∧
      Continuous (DiscreteAbelianAction.homToAdd
        (intermediateFieldUnitModuleIso.{u, v, w} E).inv) :=
  ⟨(intermediateFieldUnitModuleIso.{u, v, w} E).hom.hom.hom.hom.hom.continuous,
    (intermediateFieldUnitModuleIso.{u, v, w} E).inv.hom.hom.hom.hom.continuous⟩

/-- Original integer powers become the corresponding integer multiples
through the same coefficient arrow. -/
theorem intermediateFieldUnitModuleIso_hom_zpow
    (E : IntermediateField K L) [FiniteDimensional K E] (x : Lˣ) (n : ℤ) :
    DiscreteAbelianAction.homToAdd (intermediateFieldUnitModuleIso.{u, v, w} E).hom
        (up.{u, v, w} K L (x ^ n)) =
      n • DiscreteAbelianAction.homToAdd
        (intermediateFieldUnitModuleIso.{u, v, w} E).hom (up.{u, v, w} K L x) := by
  rw [intermediateFieldUnitModuleIso_hom_up, intermediateFieldUnitModuleIso_hom_up]
  exact up_zpow E L x n

/-- The inverse coefficient arrow has the same original integer-power law. -/
theorem intermediateFieldUnitModuleIso_inv_zpow
    (E : IntermediateField K L) [FiniteDimensional K E] (x : Lˣ) (n : ℤ) :
    DiscreteAbelianAction.homToAdd (intermediateFieldUnitModuleIso.{u, v, w} E).inv
        (up.{v, v, max u w} E L (x ^ n)) =
      n • DiscreteAbelianAction.homToAdd
        (intermediateFieldUnitModuleIso.{u, v, w} E).inv (up.{v, v, max u w} E L x) := by
  rw [intermediateFieldUnitModuleIso_inv_up, intermediateFieldUnitModuleIso_inv_up]
  exact up_zpow K L x n

/-- At the existing field-map common size, this is the original coefficient
map applied after the actual source-universe comparison. -/
theorem intermediateFieldUnitModuleIso_eq_coefficientMap
    (E : IntermediateField K L) [FiniteDimensional K E]
    (x : Carrier.{u, v, w} K L) :
    DiscreteAbelianAction.homToAdd
        (FieldMap.coefficientMap.{u, v, w, v, v} (intermediateFieldBaseChange E))
        (universeEquiv.{u, v, w, max v w} K L x) =
      DiscreteAbelianAction.homToAdd (intermediateFieldUnitModuleIso.{u, v, w} E).hom x :=
  rfl

end GaloisUnits
