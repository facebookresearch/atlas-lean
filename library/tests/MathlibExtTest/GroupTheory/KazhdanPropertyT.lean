/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.KazhdanPropertyT

/-! Tests for Kazhdan's property (T): the trivial group and every finite group with the discrete
topology have property (T). -/

namespace MathlibExtTest.GroupTheory.KazhdanPropertyT

open MathlibExt.GroupTheory.KazhdanPropertyTWanted

-- The trivial group has property (T).
example : HasPropertyT PUnit.{1} :=
  ⟨Set.univ, 1, isCompact_univ, one_pos, fun _ _ _ _ π _ _ ⟨ξ, hξ0, _⟩ =>
    ⟨ξ, hξ0, fun g => by rw [Subsingleton.elim g 1, map_one]; rfl⟩⟩

-- A finite group with the discrete topology has property (T): `(G, 1)` is a Kazhdan pair, since
-- the sum of the translates of a `(G, 1)`-invariant vector is a nonzero invariant vector.
example (G : Type) [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
    [IsTopologicalGroup G] : HasPropertyT G := by
  refine ⟨Set.univ, 1, isCompact_univ, one_pos, fun E _ _ _ π _ _ ⟨ξ, hξ0, hξ⟩ => ?_⟩
  refine ⟨∑ g, π g ξ, fun h0 => ?_, fun h => ?_⟩
  · have hlt : ‖∑ g, (π g ξ - ξ)‖ < ∑ _g : G, ‖ξ‖ :=
      (norm_sum_le _ _).trans_lt
        (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun g _ => by
          simpa using hξ g (Set.mem_univ g))
    rw [Finset.sum_sub_distrib, h0, zero_sub, norm_neg, Finset.sum_const, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℂ, norm_smul, nsmul_eq_mul, Complex.norm_natCast] at hlt
    exact lt_irrefl _ hlt
  · rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => by simp [map_mul]

end MathlibExtTest.GroupTheory.KazhdanPropertyT
