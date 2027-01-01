/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# The profinite Galois group of an intermediate field

For a finite intermediate field `E` in a Galois extension `L / K`, the existing
algebraic equivalence from the fixing subgroup of `E` to `Gal(L/E)` is continuous
for the actual Krull topologies. Its inverse is the original scalar restriction
of automorphisms. No normality of `E / K` is needed, and the universes of `K`
and `L` are independent.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped Topology

namespace IntermediateField

universe u v

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

/-- The fixing-subgroup equivalence is continuous for the induced source
Krull topology and the Krull topology after changing the base field. -/
theorem fixingSubgroupEquiv_continuous
    (E : IntermediateField K L) [FiniteDimensional K E] :
    Continuous (E.fixingSubgroupEquiv : E.fixingSubgroup → Gal(L/E)) := by
  apply continuous_of_continuousAt_one E.fixingSubgroupEquiv.toMonoidHom
    (continuousAt_def.mpr ?_)
  intro s hs
  rw [map_one] at hs
  obtain ⟨M, hM, hMs⟩ := (krullTopology_mem_nhds_one_iff E L s).mp hs
  let : FiniteDimensional E M := hM
  let : FiniteDimensional K (M.restrictScalars K) := Module.Finite.trans (R := K) E M
  apply mem_nhds_iff.mpr
  refine ⟨Subtype.val ⁻¹' ((M.restrictScalars K).fixingSubgroup : Set Gal(L/K)),
    ?_, (M.restrictScalars K).fixingSubgroup_isOpen.preimage continuous_subtype_val, ?_⟩
  · intro sigma hsigma
    apply hMs
    exact (M.mem_fixingSubgroup_iff (E.fixingSubgroupEquiv sigma)).mpr
      ((M.restrictScalars K).mem_fixingSubgroup_iff sigma.val |>.mp hsigma)
  · exact (M.restrictScalars K).fixingSubgroup.one_mem

variable [IsGalois K L]

/-- The actual fixing subgroup, with its induced Krull topology, is compact. -/
private theorem fixingSubgroup_compactSpace
    (E : IntermediateField K L) [FiniteDimensional K E] :
    CompactSpace E.fixingSubgroup :=
  isCompact_iff_compactSpace.mp E.fixingSubgroup_isClosed.isCompact

/-- The inverse fixing-subgroup equivalence is continuous for the original
Krull topologies. -/
theorem fixingSubgroupEquiv_symm_continuous
    (E : IntermediateField K L) [FiniteDimensional K E] :
    Continuous (E.fixingSubgroupEquiv.symm : Gal(L/E) → E.fixingSubgroup) := by
  let : CompactSpace E.fixingSubgroup := fixingSubgroup_compactSpace E
  exact (E.fixingSubgroupEquiv_continuous).continuous_symm_of_equiv_compact_to_t2

/-- The original fixing-subgroup equivalence with both Krull continuity proofs. -/
def fixingSubgroupContinuousMulEquiv
    (E : IntermediateField K L) [FiniteDimensional K E] :
    E.fixingSubgroup ≃ₜ* InfiniteGalois.profiniteGalGrp E L :=
  { E.fixingSubgroupEquiv with
    continuous_toFun := E.fixingSubgroupEquiv_continuous
    continuous_invFun := E.fixingSubgroupEquiv_symm_continuous }

/-- On elements of `L`, the continuous equivalence is the same automorphism
as the original fixing-subgroup element. -/
@[simp]
theorem fixingSubgroupContinuousMulEquiv_apply
    (E : IntermediateField K L) [FiniteDimensional K E]
    (sigma : E.fixingSubgroup) (x : L) :
    (E.fixingSubgroupContinuousMulEquiv sigma).toAlgHom x = sigma.val x :=
  rfl

/-- The inverse continuous equivalence is exactly scalar restriction to `K`. -/
@[simp]
theorem fixingSubgroupContinuousMulEquiv_symm_val
    (E : IntermediateField K L) [FiniteDimensional K E]
    (tau : InfiniteGalois.profiniteGalGrp E L) :
    (E.fixingSubgroupContinuousMulEquiv.symm tau).val = tau.restrictScalars K :=
  rfl

/-- The inverse keeps the same action on every element of `L`. -/
theorem fixingSubgroupContinuousMulEquiv_symm_apply
    (E : IntermediateField K L) [FiniteDimensional K E]
    (tau : InfiniteGalois.profiniteGalGrp E L) (x : L) :
    (E.fixingSubgroupContinuousMulEquiv.symm tau).val x = tau.toAlgHom x :=
  rfl

/-- The same equivalence as an isomorphism of the actual profinite groups.
The source is the closed fixing subgroup inside the original Krull group. -/
def fixingSubgroupProfiniteGalGrpIso
    (E : IntermediateField K L) [FiniteDimensional K E] :
    ProfiniteGrp.ofClosedSubgroup
        (⟨E.fixingSubgroup, E.fixingSubgroup_isClosed⟩ :
          ClosedSubgroup (InfiniteGalois.profiniteGalGrp K L)) ≅
      InfiniteGalois.profiniteGalGrp E L :=
  ProfiniteGrp.ContinuousMulEquiv.toProfiniteGrpIso E.fixingSubgroupContinuousMulEquiv

/-- The profinite isomorphism has the original pointwise automorphism. -/
@[simp]
theorem fixingSubgroupProfiniteGalGrpIso_hom_apply
    (E : IntermediateField K L) [FiniteDimensional K E]
    (sigma : E.fixingSubgroup) (x : L) :
    (E.fixingSubgroupProfiniteGalGrpIso.hom sigma).toAlgHom x = sigma.val x :=
  rfl

/-- Its inverse is the literal scalar restriction of the original automorphism. -/
@[simp]
theorem fixingSubgroupProfiniteGalGrpIso_inv_val
    (E : IntermediateField K L) [FiniteDimensional K E]
    (tau : InfiniteGalois.profiniteGalGrp E L) :
    (E.fixingSubgroupProfiniteGalGrpIso.inv tau).val = tau.restrictScalars K :=
  rfl

end IntermediateField
