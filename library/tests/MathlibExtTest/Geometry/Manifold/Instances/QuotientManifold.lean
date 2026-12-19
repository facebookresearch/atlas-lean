/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Instances.AddCircle.Real
public import MathlibExt.Geometry.Manifold.Instances.QuotientManifold

@[expose] public section

open scoped Manifold ContDiff

namespace MathlibExtTest.Geometry.Manifold.Instances.QuotientManifold

/-! ### The real line modulo the integers -/

/-- The subgroup `ℤ ⊆ ℝ` of integers, acting on `ℝ` by translation. -/
local notation "ℤℝ" => AddSubgroup.op (AddSubgroup.zmultiples (1 : ℝ))

-- The integers act freely on `ℝ` by right translation: an instance from the new module.
example : IsCancelVAdd ℤℝ ℝ := inferInstance

-- The action is properly discontinuous, so Mathlib's charted space on the orbit space exists.
example : ProperlyDiscontinuousVAdd ℤℝ ℝ := inferInstance

noncomputable example : ChartedSpace ℝ (AddAction.orbitRel.Quotient ℤℝ ℝ) := inferInstance

-- `ℝ / ℤ` is a smooth and even an analytic manifold.
example : IsManifold 𝓘(ℝ) ∞ (AddAction.orbitRel.Quotient ℤℝ ℝ) :=
  AddSubgroup.isManifold_quotient_op _

example : IsManifold 𝓘(ℝ) ω (AddAction.orbitRel.Quotient ℤℝ ℝ) :=
  AddSubgroup.isManifold_quotient_op _

-- The projection `ℝ → ℝ / ℤ` is a smooth local diffeomorphism, hence smooth, and a covering map.
example : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ (Quotient.mk (AddAction.orbitRel ℤℝ ℝ)) :=
  AddSubgroup.isLocalDiffeomorph_quotientMk_op _

example : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (Quotient.mk (AddAction.orbitRel ℤℝ ℝ)) :=
  (AddSubgroup.isLocalDiffeomorph_quotientMk_op _).contMDiff

example : IsCoveringMap (Quotient.mk (AddAction.orbitRel ℤℝ ℝ)) :=
  isAddQuotientCoveringMap_quotientMk_of_properlyDiscontinuousVAdd.isCoveringMap

/-! ### The quotient group `ℝ ⧸ ℤ` -/

-- With the charted space pushed forward along Mathlib's quotient covering map `ℝ → ℝ ⧸ ℤ`, the
-- quotient group `ℝ ⧸ ℤ` is a smooth manifold and the projection a smooth local diffeomorphism.
private theorem isDiscrete_intReal : IsDiscrete ((AddSubgroup.zmultiples (1 : ℝ) : Set ℝ)) :=
  isDiscrete_iff_discreteTopology.mpr
    (inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples (1 : ℝ))))

example :
    letI := ((AddSubgroup.zmultiples (1 : ℝ)).isAddQuotientCoveringMap
      isDiscrete_intReal).isLocalHomeomorph.chartedSpace (H := ℝ)
      ((AddSubgroup.zmultiples (1 : ℝ)).isAddQuotientCoveringMap isDiscrete_intReal).surjective
    IsManifold 𝓘(ℝ) ∞ (ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)) :=
  AddSubgroup.isManifold_quotientAddGroup _ isDiscrete_intReal

example :
    letI := ((AddSubgroup.zmultiples (1 : ℝ)).isAddQuotientCoveringMap
      isDiscrete_intReal).isLocalHomeomorph.chartedSpace (H := ℝ)
      ((AddSubgroup.zmultiples (1 : ℝ)).isAddQuotientCoveringMap isDiscrete_intReal).surjective
    IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞
      (QuotientAddGroup.mk : ℝ → ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)) :=
  AddSubgroup.isLocalDiffeomorph_quotientAddGroupMk _ isDiscrete_intReal

-- The same conclusion from the general result on quotient covering maps.
example :
    letI := ((AddSubgroup.zmultiples (1 : ℝ)).isAddQuotientCoveringMap
      isDiscrete_intReal).isLocalHomeomorph.chartedSpace (H := ℝ)
      ((AddSubgroup.zmultiples (1 : ℝ)).isAddQuotientCoveringMap isDiscrete_intReal).surjective
    IsManifold 𝓘(ℝ) ∞ (ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)) := by
  refine ((AddSubgroup.zmultiples (1 : ℝ)).isAddQuotientCoveringMap
    isDiscrete_intReal).isManifold_chartedSpace fun g => ?_
  have h : (g +ᵥ · : ℝ → ℝ) = fun x => x + AddOpposite.unop (g : ℝᵃᵒᵖ) := by
    funext x
    rw [AddSubgroup.vadd_def, AddOpposite.vadd_eq_add_unop]
  rw [h]
  exact contMDiff_add_right

/-! ### Discrete subgroups of Lie groups -/

-- A finite subgroup of a Hausdorff, locally compact Lie group is discrete, so the quotient is a
-- smooth manifold and the projection a smooth local diffeomorphism.
example {𝕜 E H G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [Group G] [TopologicalSpace G]
    [ChartedSpace H G] [IsTopologicalGroup G] [LieGroup I ∞ G] [T2Space G]
    [LocallyCompactSpace G] (Γ : Subgroup G) [Finite Γ] :
    IsManifold I ∞ (MulAction.orbitRel.Quotient Γ.op G) ∧
      IsLocalDiffeomorph I I ∞ (Quotient.mk (MulAction.orbitRel Γ.op G)) :=
  ⟨Γ.isManifold_quotient_op, Γ.isLocalDiffeomorph_quotientMk_op⟩

-- The quotient group `G ⧸ Γ` by a discrete subgroup, with no Hausdorff or local compactness
-- assumption on `G`.
example {𝕜 E H G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [Group G] [TopologicalSpace G]
    [ChartedSpace H G] [IsTopologicalGroup G] [LieGroup I ∞ G] (Γ : Subgroup G)
    (hΓ : IsDiscrete (Γ : Set G)) :
    letI := (Γ.isQuotientCoveringMap hΓ).isLocalHomeomorph.chartedSpace (H := H)
      (Γ.isQuotientCoveringMap hΓ).surjective
    IsManifold I ∞ (G ⧸ Γ) ∧ IsLocalDiffeomorph I I ∞ (QuotientGroup.mk : G → G ⧸ Γ) :=
  ⟨Γ.isManifold_quotientGroup hΓ, Γ.isLocalDiffeomorph_quotientGroupMk hΓ⟩

-- For a Hausdorff, locally compact group, the charted space on `G ⧸ Γ` is definitionally
-- Mathlib's charted space on the orbit space of right multiplication.
example {𝕜 E H G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] [Group G] [TopologicalSpace G] [ChartedSpace H G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] (Γ : Subgroup G)
    [DiscreteTopology Γ] :
    letI hΓ : IsDiscrete (Γ : Set G) := isDiscrete_iff_discreteTopology.mpr ‹_›
    (Γ.isQuotientCoveringMap hΓ).isLocalHomeomorph.chartedSpace (H := H)
        (Γ.isQuotientCoveringMap hΓ).surjective =
      inferInstanceAs (ChartedSpace H (MulAction.orbitRel.Quotient Γ.op G)) :=
  rfl

-- Edge case: the trivial subgroup of the circle.
example : IsManifold (𝓡 1) ∞ (MulAction.orbitRel.Quotient (⊥ : Subgroup Circle).op Circle) :=
  Subgroup.isManifold_quotient_op _

/-! ### A general action -/

-- A local diffeomorphism has local deck transformations between points of a fibre.
example {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N]
    [ChartedSpace H N] {f : M → N} (hf : IsLocalDiffeomorph I I ∞ f) {x y : M} (h : f x = f y) :
    ∃ φ : M → M, ContMDiffAt I I ∞ φ x ∧ φ x = y ∧ f ∘ φ =ᶠ[nhds x] f :=
  hf.exists_deck h

-- An action by smooth maps on a manifold modelled on a general model with corners.
example {𝕜 E H M G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M] [Group G] [MulAction G M]
    [ProperlyDiscontinuousSMul G M] [ContinuousConstSMul G M] [IsCancelSMul G M] [T2Space M]
    [LocallyCompactSpace M] (hG : ∀ g : G, ContMDiff I I n (g • · : M → M)) :
    IsManifold I n (MulAction.orbitRel.Quotient G M) ∧
      IsLocalDiffeomorph I I n (Quotient.mk (MulAction.orbitRel G M)) :=
  ⟨MulAction.isManifold_quotient hG, MulAction.isLocalDiffeomorph_quotientMk hG⟩

end MathlibExtTest.Geometry.Manifold.Instances.QuotientManifold
