/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.MaximalCompact
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.GroupTheory.OrderOfElement

/-!
# Tests for maximal compact subgroups under finite coverings

The first test specializes the result to connected real semisimple Lie groups with finite
centre on the base. It states maximality as equality for every compact overgroup.

The second test uses the projection from a product of discrete groups onto a torsion-free
factor. The kernel is maximal compact exactly when the other factor is finite.
-/

open scoped ContDiff Manifold

-- Smoothness supplies the regularity Mathlib uses for the tangent Lie algebra over ℝ.
example {E E₀ G G₀ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ConnectedSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [Group G₀] [TopologicalSpace G₀] [T2Space G₀] [SecondCountableTopology G₀]
    [ConnectedSpace G₀] [ChartedSpace E₀ G₀] [LieGroup 𝓘(ℝ, E₀) ∞ G₀]
    [Finite (Subgroup.center G₀)] (f : G →* G₀) (hf : IsCoveringMap f)
    (hsurj : Function.Surjective f) (hfin : ∀ y : G₀, (f ⁻¹' {y}).Finite)
    (K : Subgroup G₀) (hc : IsCompact (K : Set G₀))
    (hm : ∀ L : Subgroup G₀, K ≤ L → IsCompact (L : Set G₀) → L = K) :
    letI : ENat.LEInfty (minSmoothness ℝ 3) := by
      rw [minSmoothness_of_isRCLikeNormedField]
      infer_instance
    LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) →
    LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra 𝓘(ℝ, E₀) G₀) →
    IsCompact (f ⁻¹' (K : Set G₀)) ∧
      ∀ L : Subgroup G, K.comap f ≤ L → IsCompact (L : Set G) → L = K.comap f := fun _ _ => by
  have hK : Maximal (fun H : Subgroup G₀ => IsCompact (H : Set G₀)) K := by
    refine ⟨hc, ?_⟩
    intro L hL hle
    exact (hm L hle hL).le
  have h := hf.maximal_compact_comap hsurj hfin hK
  refine ⟨h.1, ?_⟩
  intro L hle hL
  exact le_antisymm (h.2 hL hle) hle

-- In a torsion-free discrete group every compact subgroup is trivial. Its full preimage
-- under the projection D × F → D contains a copy of F, including when F is infinite.
example (D F : Type*) [Group D] [IsMulTorsionFree D] [TopologicalSpace D] [DiscreteTopology D]
    [Group F] [TopologicalSpace F] [DiscreteTopology F] :
    Maximal (fun H : Subgroup (D × F) => IsCompact (H : Set (D × F))) (MonoidHom.fst D F).ker ↔
      Finite F := by
  constructor
  · intro h
    have : Finite (MonoidHom.fst D F).ker := h.1.finite_of_discrete.to_subtype
    let e : F → (MonoidHom.fst D F).ker := fun z => ⟨(1, z), rfl⟩
    exact Finite.of_injective e fun _ _ he =>
      congrArg (fun p : (MonoidHom.fst D F).ker => p.val.2) he
  · intro hF
    have hbot : Maximal (fun H : Subgroup D => IsCompact (H : Set D)) ⊥ := by
      refine ⟨isCompact_singleton (x := (1 : D)), ?_⟩
      intro L hL _
      have : Finite L := hL.finite_of_discrete.to_subtype
      intro x hx
      exact Subgroup.mem_bot.mpr
        (congrArg Subtype.val (isOfFinOrder_of_finite (⟨x, hx⟩ : L)).eq_one')
    have hf : IsCoveringMap (MonoidHom.fst D F) := .of_discreteTopology _
    have hfin : ∀ y : D, (MonoidHom.fst D F ⁻¹' {y}).Finite := by
      intro y
      refine (Set.finite_range (fun z : F => (y, z))).subset ?_
      rintro ⟨x, z⟩ hx
      change x = y at hx
      exact ⟨z, Prod.ext hx.symm rfl⟩
    exact hf.maximal_compact_comap (fun y => ⟨(y, 1), rfl⟩) hfin hbot
