/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Perm.Fin

/-!
# Two generators for an alternating group of odd degree at least five

Conjugating a full cycle by an adjacent transposition gives a second even permutation.
The transposition interchanges the two generators, so their subgroup is normal in the
symmetric group.
-/

open Equiv Equiv.Perm Subgroup

/-- In odd degree `2 * n + 1 ≥ 5`, two elements generate the alternating group. -/
public theorem alternatingGroup.exists_pair_generating_fin {n : ℕ} (hn : 2 ≤ n) :
    ∃ a b : alternatingGroup (Fin (2 * n + 1)), closure {a, b} = ⊤ := by
  let r := finRotate (2 * n + 1)
  let s := swap 0 (r 0)
  let t := s * r * s⁻¹
  have hr : r ∈ alternatingGroup _ := finRotate_bit1_mem_alternatingGroup
  have ht : t ∈ alternatingGroup _ := Normal.conj_mem _ hr s
  refine ⟨⟨r, hr⟩, ⟨t, ht⟩, map_subtype_inj.mp ?_⟩
  rw [MonoidHom.map_closure, Set.image_pair, Subgroup.map_top, range_subtype]
  change closure {r, t} = alternatingGroup _
  have h2 : 2 ≤ 2 * n + 1 := by omega
  have hc : IsCycle r := isCycle_finRotate_of_le h2
  have hgen : closure {r, s} = ⊤ :=
    closure_cycle_adjacent_swap hc (support_finRotate_of_le h2) 0
  have hmem : r ∈ closure {r, t} := subset_closure (by simp)
  have hnorm : (closure {r, t}).Normal := by
    rw [← normalizer_eq_top_iff, eq_top_iff, ← hgen, closure_le, Set.pair_subset_iff]
    refine ⟨le_normalizer hmem, normalizer_le_normalizer_closure _ ?_⟩
    have hs : s * t * s⁻¹ = r := by
      simp only [t, s, swap_inv, ← mul_assoc, swap_mul_self, one_mul]
      rw [mul_assoc, swap_mul_self, mul_one]
    rw [mem_normalizer_iff_conj_image_eq, Set.image_pair, MulAut.conj_apply,
      MulAut.conj_apply, hs]
    exact Set.pair_comm _ _
  refine le_antisymm ((closure_le _).mpr (Set.pair_subset_iff.mpr ⟨hr, ht⟩)) ?_
  apply alternatingGroup_le_of_normal (by rw [Nat.card_fin]; omega)
  exact (nontrivial_iff_exists_ne_one _).mpr ⟨r, hmem, hc.ne_one⟩
