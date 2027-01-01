/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import MathlibExt.GroupTheory.DenseTorsionFreeGroupsKourovka1Problem63ExistsDenseTorsionFreeNotLocallyCyclicHolds

/-! # Tests for the existence of a dense torsion-free group that is not locally cyclic -/

open MathlibExt.GroupTheory.DenseTorsionFreeGroupsKourovka1Problem63Wanted

-- A nontrivial element has infinite order, and a finite set witnesses failure of local cyclicity.
example : ∃ (G : Type) (_ : Group G) (x : G) (s : Finset G),
    x ≠ 1 ∧ (∀ n : ℕ, 0 < n → x ^ n ≠ 1) ∧
      ¬ IsCyclic (Subgroup.closure (s : Set G)) ∧
      ∀ H : Subgroup G, IsIsolated H → x ∈ H → H = ⊤ := by
  obtain ⟨G, groupG, hfree, hdense, hlocal⟩ := existsDenseTorsionFreeNotLocallyCyclic_holds
  change ¬ ∀ s : Finset G, IsCyclic (Subgroup.closure (s : Set G)) at hlocal
  obtain ⟨s, hs⟩ := Classical.not_forall.mp hlocal
  have hG : Nontrivial G := by
    by_contra h
    have : Subsingleton G := not_nontrivial_iff_subsingleton.mp h
    exact hs (inferInstanceAs (IsCyclic (Subgroup.closure (s : Set G))))
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  refine ⟨G, groupG, x, s, hx, ?_, hs, ?_⟩
  · intro n hn hp
    exact hx ((isOfFinOrder_iff_eq_one x).mp (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hp⟩))
  · intro H hH hxH
    rcases hdense H hH with h | h
    · exact (hx (Subgroup.mem_bot.mp (h ▸ hxH))).elim
    · exact h

-- Both extremal subgroups are isolated, and every proper isolated subgroup is trivial.
example : ∃ (G : Type) (_ : Group G) (_ : Nontrivial G),
    ∀ H : Subgroup G, IsIsolated H ↔ H = ⊥ ∨ H = ⊤ := by
  obtain ⟨G, groupG, hfree, hdense, hlocal⟩ := existsDenseTorsionFreeNotLocallyCyclic_holds
  have hG : Nontrivial G := by
    by_contra h
    have : Subsingleton G := not_nontrivial_iff_subsingleton.mp h
    exact hlocal (fun _ => inferInstance)
  refine ⟨G, groupG, hG, fun H => ⟨hdense H, ?_⟩⟩
  rintro (rfl | rfl) x n hn hp
  · exact Subgroup.mem_bot.mpr
      ((pow_eq_one_iff_left hn.ne').mp (Subgroup.mem_bot.mp hp))
  · exact Subgroup.mem_top x
