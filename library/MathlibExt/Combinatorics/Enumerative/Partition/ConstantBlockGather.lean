/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Multiset.Bind
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Fintype.BigOperators

/-!
# Grouping and gathering constant blocks

For a multiset of nonempty constant blocks with support $1, \dots, k$, record the sizes
of the blocks at each value. Rebuilding the blocks preserves multiplicities, so the proofs
from `ColoredPartitionsEulerTypeComplete` also apply to `DistinctConstantBlockPartitions`.
-/

namespace MetaMathlibExt.ConstantBlockGather

open Multiset

@[expose] public def IsConstant (b : Multiset ℕ) : Prop :=
  ∃ x c : ℕ, 0 < c ∧ b = replicate c x

@[expose] public def group (P : Multiset (Multiset ℕ)) (x : ℕ) : Multiset ℕ :=
  (P.filter (x ∈ ·)).map card

public lemma mem_group {P : Multiset (Multiset ℕ)} {x m : ℕ}
    (hP : ∀ b ∈ P, IsConstant b) : m ∈ group P x ↔ 0 < m ∧ replicate m x ∈ P := by
  constructor
  · intro hm
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hm
    obtain ⟨hb, hx⟩ := mem_filter.mp hb
    obtain ⟨y, l, hl, rfl⟩ := hP b hb
    obtain rfl := eq_of_mem_replicate hx
    simpa only [card_replicate] using And.intro hl hb
  · rintro ⟨hm, hb⟩
    exact mem_map.mpr ⟨_, mem_filter.mpr ⟨hb, mem_replicate.mpr ⟨hm.ne', rfl⟩⟩,
      card_replicate _ _⟩

public lemma count_group {P : Multiset (Multiset ℕ)} {x m : ℕ}
    (hP : ∀ b ∈ P, IsConstant b) : (group P x).count m = P.count (replicate m x) := by
  unfold group
  rw [count_map, filter_filter]
  have hfilter : P.filter (fun b => m = b.card ∧ x ∈ b) = P.filter (replicate m x = ·) := by
    refine filter_congr fun b hb => ?_
    constructor
    · rintro ⟨hcard, hx⟩
      obtain ⟨y, l, _, rfl⟩ := hP b hb
      obtain rfl := eq_of_mem_replicate hx
      simp only [card_replicate] at hcard
      rw [hcard]
    · rintro rfl
      obtain ⟨y, l, hl, heq⟩ := hP _ hb
      have hml : m = l := by simpa only [card_replicate] using congrArg card heq
      exact ⟨(card_replicate m x).symm, mem_replicate.mpr ⟨hml.trans_ne hl.ne', rfl⟩⟩
  rw [hfilter, ← count_eq_card_filter_eq]

public lemma sum_group_pos {P : Multiset (Multiset ℕ)} {k : ℕ}
    (hsupp : P.join.toFinset = Finset.Icc 1 k) (i : Fin k) : 0 < (group P (i.val + 1)).sum := by
  have hx : i.val + 1 ∈ P.join := by
    rw [← mem_toFinset, hsupp, Finset.mem_Icc]
    omega
  obtain ⟨b, hb, hx⟩ := mem_join.mp hx
  have hm : b.card ∈ group P (i.val + 1) := mem_map.mpr ⟨b, mem_filter.mpr ⟨hb, hx⟩, rfl⟩
  exact (card_pos_iff_exists_mem.mpr ⟨_, hx⟩).trans_le (le_sum_of_mem hm)

@[expose] public def gather {k : ℕ} (sizes : Fin k → Multiset ℕ) : Multiset (Multiset ℕ) :=
  (↑(List.finRange k) : Multiset (Fin k)).bind fun i =>
    (sizes i).map fun m => replicate m (i.val + 1)

public lemma mem_gather {k : ℕ} {sizes : Fin k → Multiset ℕ} {b : Multiset ℕ} :
    b ∈ gather sizes ↔ ∃ i, ∃ m ∈ sizes i, replicate m (i.val + 1) = b := by
  simp [gather]

public lemma gather_constant {k : ℕ} {sizes : Fin k → Multiset ℕ}
    (hpos : ∀ i m, m ∈ sizes i → 0 < m) : ∀ b ∈ gather sizes, IsConstant b := by
  intro b hb
  obtain ⟨i, m, hm, rfl⟩ := mem_gather.mp hb
  exact ⟨_, _, hpos i m hm, rfl⟩

public lemma card_join_gather {k : ℕ} (sizes : Fin k → Multiset ℕ) :
    (gather sizes).join.card = (List.ofFn fun i => (sizes i).sum).sum := by
  simp only [gather, card_join, map_bind, sum_bind, map_map, Function.comp_apply,
    card_replicate, map_id', map_coe, sum_coe, List.ofFn_eq_map]

public lemma support_gather {k : ℕ} {sizes : Fin k → Multiset ℕ}
    (hpos : ∀ i m, m ∈ sizes i → 0 < m) (hne : ∀ i, sizes i ≠ 0) :
    (gather sizes).join.toFinset = Finset.Icc 1 k := by
  ext x
  rw [mem_toFinset, mem_join, Finset.mem_Icc]
  constructor
  · rintro ⟨b, hb, hx⟩
    obtain ⟨i, m, _, rfl⟩ := mem_gather.mp hb
    obtain rfl := eq_of_mem_replicate hx
    have := i.isLt
    omega
  · intro hx
    let i : Fin k := ⟨x - 1, by omega⟩
    have hi : i.val + 1 = x := by dsimp [i]; omega
    obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero (hne i)
    exact ⟨_, mem_gather.mpr ⟨i, m, hm, rfl⟩, mem_replicate.mpr ⟨(hpos i m hm).ne', hi.symm⟩⟩

public lemma count_gather {k : ℕ} {sizes : Fin k → Multiset ℕ}
    (hpos : ∀ i m, m ∈ sizes i → 0 < m) (i : Fin k) (m : ℕ) :
    (gather sizes).count (replicate m (i.val + 1)) = (sizes i).count m := by
  unfold gather
  rw [count_bind]
  change ∑ j : Fin k,
      ((sizes j).map fun l => replicate l (j.val + 1)).count (replicate m (i.val + 1)) = _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact count_map_eq_count' _ _ (replicate_left_injective _) _
  · intro j _ hji
    rw [count_eq_zero]
    intro hmem
    obtain ⟨l, hl, heq⟩ := mem_map.mp hmem
    have hval : j.val + 1 = i.val + 1 :=
      (eq_replicate.mp heq).2 _ (mem_replicate.mpr ⟨(hpos j l hl).ne', rfl⟩)
    exact hji (Fin.ext (Nat.add_right_cancel hval))

public lemma group_gather {k : ℕ} {sizes : Fin k → Multiset ℕ}
    (hpos : ∀ i m, m ∈ sizes i → 0 < m) (i : Fin k) :
    group (gather sizes) (i.val + 1) = sizes i := by
  ext m
  rw [count_group (gather_constant hpos), count_gather hpos]

public lemma gather_group {P : Multiset (Multiset ℕ)} {k : ℕ}
    (hconst : ∀ b ∈ P, IsConstant b) (hsupp : P.join.toFinset = Finset.Icc 1 k) :
    gather (fun i : Fin k => group P (i.val + 1)) = P := by
  have hpos : ∀ (i : Fin k) m, m ∈ group P (i.val + 1) → 0 < m :=
    fun _ _ hm => ((mem_group hconst).mp hm).1
  ext b
  by_cases hb : b ∈ P
  · obtain ⟨x, m, hm, rfl⟩ := hconst b hb
    have hx : x ∈ P.join.toFinset :=
      mem_toFinset.mpr (mem_join.mpr ⟨_, hb, mem_replicate.mpr ⟨hm.ne', rfl⟩⟩)
    rw [hsupp, Finset.mem_Icc] at hx
    let i : Fin k := ⟨x - 1, by omega⟩
    have hi : i.val + 1 = x := by dsimp [i]; omega
    rw [← hi, count_gather hpos, count_group hconst]
  · rw [count_eq_zero.mpr hb, count_eq_zero, mem_gather]
    rintro ⟨i, m, hm, rfl⟩
    exact hb ((mem_group hconst).mp hm).2

end MetaMathlibExt.ConstantBlockGather
