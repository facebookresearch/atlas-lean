/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.Transposition.Localization
public import CSLibExt.Bioinformatics.Rearrangement.Transposition.MarkedState
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Relating a marked state to a framed permutation

An embedding identifies marked labels with ambient positions. The finite orbit computation in
the checker counts the same cycles as the permutation on those labels.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph

open Equiv Equiv.Perm MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions

/-- An invariant marked set with faithful successor action and relative order. -/
structure MarkModel {n : ℕ} {p : List ℕ} (h : Framed n p) (m : ℕ) (s : MarkedEdges.State) where
  /-- Current ambient position of a marked label. -/
  e : Fin m ↪ Fin (n + 2)
  /-- Local successor permutation. -/
  perm : Perm (Fin m)
  /-- The order lists every mark once. -/
  order_perm : s.order.Perm (List.range m)
  /-- The successor table has an entry for each mark. -/
  len : s.succ.length = m
  /-- The local table computes the local permutation. -/
  succ_eq (u : Fin m) : s.succ.getD u.val 0 = (perm u).val
  /-- The embedding intertwines the two successor actions. -/
  act (u : Fin m) : h.cyc (e u) = e (perm u)
  /-- All marked positions are admissible as positive cut indices. -/
  pos (u : Fin m) : 0 < (e u).val
  /-- The current local order agrees with the order of the ambient positions. -/
  ord {u v : Fin m} : (e u).val < (e v).val ↔ s.order.idxOf u.val < s.order.idxOf v.val

private lemma orbit_of_model {m : ℕ} (s : MarkedEdges.State) (σ : Perm (Fin m))
    (len : s.succ.length = m)
    (hs : ∀ u : Fin m, s.succ.getD u.val 0 = (σ u).val) (x : Fin m) :
    MarkedEdges.orbit s x.val = (cls (SameCycle.setoid σ) x).map Fin.valEmbedding := by
  have iter (k : ℕ) : (s.succ.getD · 0)^[k] x.val = ((σ ^ k) x).val := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', pow_succ', Perm.mul_apply, ih, hs]
  ext j
  simp only [MarkedEdges.orbit, MarkedEdges.orbitList, List.mem_toFinset, List.mem_dedup,
      List.mem_iterate, len, Finset.mem_map, mem_cls,
    Fin.valEmbedding_apply]
  constructor
  · rintro ⟨u, _, rfl⟩
    exact ⟨(σ ^ u) x, (show σ.SameCycle x _ from ⟨u, by simp⟩), (iter u).symm⟩
  · rintro ⟨y, hxy, rfl⟩
    change σ.SameCycle x y at hxy
    by_cases hx : x ∈ σ.support
    · obtain ⟨k, hk, he⟩ := hxy.exists_pow_eq_of_mem_support hx
      have bound := Finset.card_le_univ (σ.cycleOf x).support
      rw [Fintype.card_fin] at bound
      exact ⟨k, hk.trans_le bound, (iter k).trans (congrArg Fin.val he) |>.symm⟩
    · have pos : 0 < m := Nat.zero_lt_of_lt x.isLt
      exact ⟨0, pos, (congrArg Fin.val (hxy.eq_of_left (notMem_support.1 hx))).symm⟩

/-- The bounded orbit computation agrees with odd mass on the marked permutation. -/
lemma MarkModel.count_eq {n m : ℕ} {p : List ℕ} {h : Framed n p} {s : MarkedEdges.State}
    (M : MarkModel h m s) : MarkedEdges.countOdd s = oddMass (SameCycle.setoid M.perm) := by
  classical
  have idxs : Finset.range m = Finset.univ.map (Fin.valEmbedding (n := m)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_map, Fin.valEmbedding_apply, Finset.mem_univ, true_and]
    exact ⟨fun hi => ⟨⟨i, hi⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.isLt⟩
  have cover := orbit_of_model s M.perm M.len M.succ_eq
  have eqMass : ∑ i ∈ Finset.range m, oddWeight (MarkedEdges.orbit s i).card =
      oddMass (SameCycle.setoid M.perm) := by
    rw [idxs, Finset.sum_map]
    simp only [Fin.valEmbedding_apply, cover, Finset.card_map, oddMass]
  have self (i : ℕ) (hi : i ∈ Finset.range m) : i ∈ MarkedEdges.orbit s i := by
    let u : Fin m := ⟨i, Finset.mem_range.1 hi⟩
    rw [show MarkedEdges.orbit s i = _ from cover u]
    exact Finset.mem_map.2 ⟨u, mem_cls.2 (SameCycle.refl _ _), rfl⟩
  have sub (i : ℕ) (hi : i ∈ Finset.range m) : MarkedEdges.orbit s i ⊆ Finset.range m := by
    let u : Fin m := ⟨i, Finset.mem_range.1 hi⟩
    rw [show MarkedEdges.orbit s i = _ from cover u, idxs]
    exact Finset.map_subset_map.2 (Finset.subset_univ _)
  have same (i : ℕ) (hi : i ∈ Finset.range m) (j : ℕ) (hj : j ∈ MarkedEdges.orbit s i) :
      MarkedEdges.orbit s j = MarkedEdges.orbit s i := by
    let u : Fin m := ⟨i, Finset.mem_range.1 hi⟩
    rw [show MarkedEdges.orbit s i = _ from cover u] at hj ⊢
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hj
    rw [Fin.valEmbedding_apply, cover, cls_eq_of_rel (mem_cls.1 hv)]
  rw [← eqMass, sum_oddWeight_eq self sub same]
  congr 1
  unfold MarkedEdges.countOdd
  rw [M.len, ← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
      List.toFinset_range]
  congr 1
  apply Finset.filter_congr
  intro a _
  have card : (MarkedEdges.orbitList s a).toFinset.card = (MarkedEdges.orbitList s a).length :=
    List.toFinset_card_of_nodup (List.nodup_dedup _)
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Nat.odd_iff, card,
    MarkedEdges.orbit, List.mem_toFinset]

end WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph
