/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import Mathlib.FieldTheory.Galois.Infinite
public import MathlibExt.FieldTheory.Galois.IntermediateFieldContinuousUnitModule

/-!
# The finite Galois field of an open normal subgroup

Inside the given ambient Galois field, an open normal subgroup fixes a
finite Galois intermediate field. Its quotient is the native finite
Galois quotient, and the field-base-change restriction factors through
the chosen subgroup.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

universe u v

namespace GaloisUnits

variable {k : Type u} {Ω : Type v} [Field k] [Field Ω] [Algebra k Ω] [IsGalois k Ω]

/-- The fixed field inside the given ambient Galois field. -/
abbrev openNormalFixedField
    (W : OpenNormalSubgroup (InfiniteGalois.profiniteGalGrp k Ω)) :
    IntermediateField k Ω :=
  IntermediateField.fixedField W.toSubgroup

/-- The fixing subgroup is exactly the prescribed open normal subgroup. -/
theorem openNormalFixedField_fixingSubgroup
    (W : OpenNormalSubgroup (InfiniteGalois.profiniteGalGrp k Ω)) :
    (openNormalFixedField W).fixingSubgroup = W.toSubgroup :=
  InfiniteGalois.fixingSubgroup_fixedField
    (⟨W.toSubgroup, W.toOpenSubgroup.isClosed⟩ : ClosedSubgroup Gal(Ω/k))

/-- The original fixed field is finite and Galois over the base. -/
theorem openNormalFixedField_finite_galois
    (W : OpenNormalSubgroup (InfiniteGalois.profiniteGalGrp k Ω)) :
    FiniteDimensional k (openNormalFixedField W) ∧ IsGalois k (openNormalFixedField W) := by
  apply (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois (openNormalFixedField W)).1
  rw [openNormalFixedField_fixingSubgroup W]
  exact ⟨W.toOpenSubgroup.isOpen, W.isNormal'⟩

/-- The actual quotient acts on its fixed field by the native Galois isomorphism. -/
def openNormalFixedFieldQuotientEquiv
    (W : OpenNormalSubgroup (InfiniteGalois.profiniteGalGrp k Ω)) :
    (InfiniteGalois.profiniteGalGrp k Ω ⧸ W.toSubgroup) ≃*
      Gal(openNormalFixedField W/k) := by
  let H : ClosedSubgroup Gal(Ω/k) := ⟨W.toSubgroup, W.toOpenSubgroup.isClosed⟩
  let _ : H.Normal := W.isNormal'
  exact InfiniteGalois.normalAutEquivQuotient H

/-- The literal base-change Galois restriction, valued in the prescribed
open normal subgroup. The ambient field is unchanged. -/
def openNormalFixedFieldRestriction
    (W : OpenNormalSubgroup (InfiniteGalois.profiniteGalGrp k Ω)) :
    Gal(Ω/openNormalFixedField W) →ₜ* W.toOpenSubgroup := by
  let E := openNormalFixedField W
  let φ := FieldMap.restrictContinuous (intermediateFieldBaseChange E)
  have hmem (τ : Gal(Ω/E)) : φ τ ∈ W.toSubgroup := by
    let s : E.fixingSubgroup := E.fixingSubgroupEquiv.symm τ
    have he : φ τ = s.val := by
      apply AlgEquiv.ext
      intro x
      have h := FieldMap.restrictHom_comm (intermediateFieldBaseChange E) τ x
      exact h
    rw [he, ← openNormalFixedField_fixingSubgroup W]
    exact s.property
  exact ⟨φ.toMonoidHom.codRestrict W.toSubgroup hmem, φ.continuous.subtype_mk hmem⟩

/-- Inclusion after the restricted map gives the literal field-base-change
Galois restriction. -/
theorem openNormalFixedFieldRestriction_comp
    (W : OpenNormalSubgroup (InfiniteGalois.profiniteGalGrp k Ω)) :
    (⟨W.toSubgroup.subtype, continuous_subtype_val⟩ :
        W.toOpenSubgroup →ₜ* Gal(Ω/k)).comp (openNormalFixedFieldRestriction W) =
      FieldMap.restrictContinuous (intermediateFieldBaseChange (openNormalFixedField W)) := by
  apply ContinuousMonoidHom.ext
  intro τ
  rfl

end GaloisUnits
