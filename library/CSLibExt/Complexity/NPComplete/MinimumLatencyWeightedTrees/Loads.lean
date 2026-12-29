/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreePartitionDefs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Cumulative loads for the tree latency reduction
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads

open ThreePartition Finset

variable {n : ℕ}

/-- The total weight `w` of the items that `f` assigns to a group with index below `t`. -/
def loadBefore (w f : Fin n → ℕ) (t : ℕ) : ℕ := ∑ i, if f i < t then w i else 0

/-- The scaled weight `1 + (l.length + 4) * l[i]` of item `i` of the list `l`. -/
def weight (l : List ℕ) (i : Fin l.length) : ℕ := 1 + (l.length + 4) * l.getD i 0

/-- The scaled target `3 + (l.length + 4) * b` for a group of three items with sum `b`. -/
def quota (l : List ℕ) (b : ℕ) : ℕ := 3 + (l.length + 4) * b

private theorem loadBefore_succ (w f : Fin n → ℕ) (t : ℕ) :
    loadBefore w f (t + 1) = loadBefore w f t + ∑ i, if f i = t then w i else 0 := by
  unfold loadBefore
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> omega

/-- Every scaled item weight is positive. -/
theorem weight_pos (l : List ℕ) (i : Fin l.length) : 0 < weight l i := by
  unfold weight
  omega

private theorem atQuota (l : List ℕ) (b : ℕ) (a : List ℕ) (t : ℕ) :
    (∑ i : Fin l.length, if a.getD i 0 = t then weight l i else 0) = quota l b ↔
      ((List.range l.length).filter (fun j => a.getD j 0 == t)).length = 3 ∧
      (∑ j ∈ range l.length, if a.getD j 0 = t then l.getD j 0 else 0) = b := by
  have h : (∑ i : Fin l.length, if a.getD i 0 = t then weight l i else 0) =
      ((List.range l.length).filter (fun j => a.getD j 0 == t)).length +
        (l.length + 4) * ∑ j ∈ range l.length, if a.getD j 0 = t then l.getD j 0 else 0 := by
    unfold weight
    rw [Fin.sum_univ_eq_sum_range (fun i =>
      if a.getD i 0 = t then 1 + (l.length + 4) * l.getD i 0 else 0)]
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter (fun j => a.getD j 0 == t)),
      List.toFinset_filter, List.toFinset_range, mul_sum]
    simp only [beq_iff_eq]
    rw [← Nat.cast_id (#{x ∈ range l.length | a.getD x 0 = t}), ← sum_boole,
      ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split <;> simp
  rw [h, quota]
  generalize hs : (∑ j ∈ range l.length, if a.getD j 0 = t then l.getD j 0 else 0) = s
  generalize hc : ((List.range l.length).filter (fun j => a.getD j 0 == t)).length = c
  have hc' : c ≤ l.length := by
    rw [← hc]
    exact (List.length_filter_le _ _).trans_eq List.length_range
  constructor
  · intro he
    have he' := congrArg (· % (l.length + 4)) he
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at he'
    exact ⟨he', Nat.eq_of_mul_eq_mul_left (by omega : 0 < l.length + 4) (by omega)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The weights sum to `m * b`, and for some labelling `f` the weights of the items with label at
most `t` sum to `(t + 1) * b` for every `t < m`. If all weights are positive, every label is below
`m`, so `f` assigns the items to `m` groups of load `b`; an item of weight zero may have any label.
-/
def Balanced (m b : ℕ) (w : Fin n → ℕ) : Prop :=
  (∑ i, w i) = m * b ∧ ∃ f : Fin n → ℕ, ∀ t < m, loadBefore w f (t + 1) = (t + 1) * b

/-- A 3-PARTITION list is feasible exactly when its scaled weights are balanced at the quota. -/
theorem feasible_iff (l : List ℕ) (b : ℕ) :
    ThreePartitionFeasible (l, b) ↔ Balanced (l.length / 3) (quota l b) (weight l) := by
  constructor
  · rintro ⟨a, -, ha, ht⟩
    let f : Fin l.length → ℕ := fun i => a.getD i 0
    have hp : ∀ t ≤ l.length / 3, loadBefore (weight l) f t = t * quota l b := by
      intro t
      induction t with
      | zero => simp [loadBefore]
      | succ t ih =>
        intro h
        rw [loadBefore_succ, ih (by omega), (atQuota l b a t).mpr (ht t h), Nat.succ_mul]
    refine ⟨?_, f, fun t h => hp _ h⟩
    rw [← hp _ le_rfl]
    exact sum_congr rfl fun i _ => (ite_eq_left (ha i i.isLt)).symm
  · rintro ⟨hs, f, hf⟩
    let m := l.length / 3
    have hp : ∀ t ≤ m, loadBefore (weight l) f t = t * quota l b := by
      rintro (_ | t) h
      · simp [loadBefore]
      · exact hf t h
    have hr : ∀ i, f i < m := by
      intro i
      by_contra hi
      have hl : loadBefore (weight l) f m < ∑ j, weight l j := by
        apply sum_lt_sum (fun j _ => by split <;> omega)
        exact ⟨i, mem_univ _, by rw [ite_eq_right hi]; exact weight_pos _ _⟩
      rw [hp m le_rfl, hs] at hl
      exact lt_irrefl _ hl
    let a := List.ofFn f
    have ha : ∀ i : Fin l.length, a.getD i 0 = f i := fun i => by
      simp [a, List.getD_eq_getElem?_getD, i.isLt]
    refine ⟨a, List.length_ofFn, fun j hj => ?_, fun t ht => ?_⟩
    · rw [ha ⟨j, hj⟩]
      exact hr _
    · apply (atQuota l b a t).mp
      have he := hp (t + 1) ht
      rw [loadBefore_succ, hp t (Nat.le_of_lt ht), Nat.succ_mul, Nat.add_left_cancel_iff] at he
      simp only [ha]
      exact he

end MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads
