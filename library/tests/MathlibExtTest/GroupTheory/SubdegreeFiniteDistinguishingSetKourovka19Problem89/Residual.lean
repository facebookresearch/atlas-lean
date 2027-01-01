/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Residual

/-!
# Prescribing a value and passing to finite images
-/

open DistinguishingSet

example (G : Type) [Group G] [Finite G] (p : SimpleProjection G) (s : p.S) :
    ∃ x ∈ commutator G, p.proj x = s ∧
      ∀ q : SimpleProjection G, p.proj.ker ≠ q.proj.ker → q.proj x = 1 := by
  obtain ⟨x, hx, he⟩ := p.map_support.ge (Subgroup.mem_top s)
  exact ⟨x, p.support_le_derived hx, he, fun q h => p.support_le_other q h hx⟩

example (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal] (d : ℕ)
    (h : SmallMaps (d + 1) G) :
    DetectsDerived (d + 1) (sectionResidual d (G ⧸ N)) :=
  BoundedSection.detects_residual
    ⟨G, inferInstance, inferInstance, h, QuotientGroup.mk' N, QuotientGroup.mk'_surjective N⟩
