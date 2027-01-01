/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Normal subgroups of an alternating group that contain a 3-cycle

For `n ≥ 5`, a normal subgroup of the alternating group of `Fin n` that contains a 3-cycle
contains every 3-cycle and is the whole alternating group.
-/

namespace MetaMathlibExt

open Equiv Equiv.Perm

/-- **A normal subgroup of the alternating group of degree at least five that contains a
3-cycle is the whole group.** Let $n \ge 5$ and let $N$ be a normal subgroup of the alternating
group $A_n$ of the $n$-element set $\{0, \dots, n - 1\}$ (`Fin n`). If $N$ contains an element
whose permutation is a 3-cycle, then $N$ contains every element of $A_n$ whose permutation is a
3-cycle, and $N = A_n$.

Source: as stated on the repository page
[A normal subgroup of the alternating group of degree at least five that contains a 3-cycle is the whole group](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/GroupTheory/permutation-groups/symmetric-groups/simplicity-of-alternating-groups/normal-subgroup-of-alternating-group-containing-a-three-cycle.md),
which credits [J. S. Milne, *Group Theory* (version 4.01, Chapter 4, Lemma 4.35 and its proof,
p. 69)][milne2025gt] (not read; unverified). -/
public theorem alternatingGroup_normal_eq_top_of_isThreeCycle_mem (n : ℕ) (hn : 5 ≤ n)
    (N : Subgroup (alternatingGroup (Fin n))) (hN : N.Normal)
    (h3 : ∃ g ∈ N, IsThreeCycle (g : Perm (Fin n))) :
    (∀ g : alternatingGroup (Fin n), IsThreeCycle (g : Perm (Fin n)) → g ∈ N) ∧ N = ⊤ := by
  obtain ⟨g, hgN, hg⟩ := h3
  -- Two 3-cycles have the same cycle type, so they are conjugate in the symmetric group; a
  -- 3-cycle fixes at least two points when `n ≥ 5`, so they are conjugate in `A_n`, and the
  -- normal subgroup `N` contains every 3-cycle.
  have hall : ∀ h : alternatingGroup (Fin n), IsThreeCycle (h : Perm (Fin n)) → h ∈ N := by
    intro h hh
    have hc : IsConj g h := alternatingGroup.isConj_of
      (isConj_iff_cycleType_eq.2 (hg.trans hh.symm)) (by rw [hg.card_support]; simpa using hn)
    obtain ⟨c, hc⟩ := isConj_iff.mp hc
    rw [← hc]
    exact hN.conj_mem g hgN c
  refine ⟨hall, eq_top_iff.mpr fun x _ => ?_⟩
  -- The 3-cycles generate `A_n`.
  have hle : Subgroup.closure {σ : Perm (Fin n) | IsThreeCycle σ} ≤
      N.map (alternatingGroup (Fin n)).subtype := by
    rw [Subgroup.closure_le]
    intro σ hσ
    exact ⟨⟨σ, hσ.mem_alternatingGroup⟩, hall ⟨σ, hσ.mem_alternatingGroup⟩ hσ, rfl⟩
  rw [closure_three_cycles_eq_alternating] at hle
  obtain ⟨y, hy, hyx⟩ := hle x.2
  exact (Subtype.ext hyx : y = x) ▸ hy

end MetaMathlibExt
