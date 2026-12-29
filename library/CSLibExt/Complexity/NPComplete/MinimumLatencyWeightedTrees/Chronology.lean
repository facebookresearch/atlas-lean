/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Timing
import Mathlib.Tactic.Ring

/-!
# Differences of consecutive deadlines in the latency instance
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads

open Finset

variable {n m : ℕ} {v t g : Token n m → ℕ} {w : Fin n → ℕ} {P C : ℕ} {x y : Token n m}

/-- The first job of the arm for a job on an arm, and the job itself otherwise. -/
def owner : Token n m → Token n m
  | .inl (i,_) => point i 0
  | .inr u => .inr u

/-- Jobs with equal values in an exclusive order have the same owner. -/
theorem owner_eq (he : Exclusive g) (h : g x = g y) : owner x = owner y := by
  rcases he _ _ h with rfl | ⟨i,j,k,rfl,rfl⟩ <;> rfl

/-- Jobs with the same owner have the same anchor. -/
theorem anchor_eq (w : Fin n → ℕ) (h : owner x = owner y) : anchor w x = anchor w y := by
  rcases x with ⟨i,j⟩ | x <;> rcases y with ⟨a,k⟩ | y <;>
    simp only [owner, point, anchor, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      and_true, reduceCtorEq] at h ⊢
  exact congrArg w h

/-- In the order `t`, the job `x` comes before `y` with nothing strictly between them. -/
def Adjacent (t : Token n m → ℕ) (x y : Token n m) :=
  t x < t y ∧ ∀ z, t z < t y → t z ≤ t x

/-- Every job comes first in the order or has an immediate predecessor. -/
theorem first_or_prev (t : Token n m → ℕ) (y : Token n m) :
    (∀ z, t y ≤ t z) ∨ ∃ x, Adjacent t x y := by
  by_cases h : (univ.filter fun z => t z < t y).Nonempty
  · obtain ⟨x,hx,hmax⟩ := exists_max_image _ t h
    exact .inr ⟨x,(mem_filter.mp hx).2,fun z hz => hmax z (mem_filter.mpr ⟨mem_univ _,hz⟩)⟩
  · exact .inl fun z => le_of_not_gt fun hz => h ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩

/-- An injective order refines an exclusive one that ties neighbours with the same owner. -/
theorem make_groups (ht : Function.Injective t) :
    ∃ g, Exclusive g ∧ Refines t g ∧ ∀ x y, Adjacent t x y → owner x = owner y → g x = g y := by
  classical
  let S (y : Token n m) := univ.filter fun x => t x < t y ∧ owner x ≠ owner y
  let G := fun y => (S y).sup fun x => t x + 1
  have small (y) : G y ≤ t y := Finset.sup_le fun x hx => (mem_filter.mp hx).2.1
  have strict (x y) (h : t x < t y) (hne : owner x ≠ owner y) : G x < G y :=
    lt_of_le_of_lt (small x) (le_sup (f := fun p => t p + 1) (mem_filter.mpr ⟨mem_univ _,h,hne⟩))
  have mono (x y) (h : t x < t y) : G x ≤ G y := by
    by_cases he : owner x = owner y
    · apply Finset.sup_le
      intro z hz
      obtain ⟨-,htz,hne⟩ := mem_filter.mp hz
      exact le_sup (f := fun p => t p + 1) (mem_filter.mpr ⟨mem_univ _,htz.trans h,he ▸ hne⟩)
    · exact (strict _ _ h he).le
  refine ⟨G, ?_, ?_, ?_⟩
  · intro x y h
    have ho : owner x = owner y := by
      by_contra hn
      rcases lt_trichotomy (t x) (t y) with hl | he | hl
      · exact (strict _ _ hl hn).ne h
      · exact hn (congrArg owner (ht he))
      · exact (strict _ _ hl (Ne.symm hn)).ne h.symm
    rcases x with ⟨i,j⟩ | x <;> rcases y with ⟨a,k⟩ | y <;>
      simp only [owner, point, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, and_true,
        reduceCtorEq] at ho
    · subst a
      exact .inr ⟨i,j.val,k.val,by simp [point, min_eq_left (Nat.le_of_lt_succ j.isLt)],
        by simp [point, min_eq_left (Nat.le_of_lt_succ k.isLt)]⟩
    · exact .inl (congrArg Sum.inr ho)
  · intro x y h
    rcases lt_trichotomy (t x) (t y) with h' | h' | h'
    · exact h'
    · exact (h.ne (congrArg G (ht h'))).elim
    · exact (h.not_ge (mono _ _ h')).elim
  · intro x y h he
    apply le_antisymm (mono _ _ h.1)
    apply Finset.sup_le
    intro z hz
    obtain ⟨-,htz,hne⟩ := mem_filter.mp hz
    have hl : t z < t x := (h.2 _ htz).lt_of_ne (fun e => hne ((congrArg owner (ht e)).trans he))
    exact le_sup (f := fun p => t p + 1) (mem_filter.mpr ⟨mem_univ _,hl,he.symm ▸ hne⟩)

/-- The sum over jobs before `y` is the sum over those before its predecessor `x`, plus `a x`. -/
theorem prev_sum (ht : Function.Injective t) (h : Adjacent t x y) (a : Token n m → ℕ) :
    (∑ z, if t z < t y then a z else 0) = (∑ z, if t z < t x then a z else 0) + a x := by
  classical
  have he : (∑ z, if z = x then a z else 0) = a x := by simp
  conv => rhs; arg 2; rw [← he]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  have := h.2 z
  have := h.1
  by_cases hz : z = x
  · subst z; simp [h.1]
  · have := mt (@ht z x) hz
    split_ifs <;> omega

private theorem next_overhead (he : Exclusive g) (hr : Refines t g) (h : Adjacent t x y)
    (hne : g x ≠ g y) (w : Fin n → ℕ) :
    preceding g w y = preceding g w x + anchor w x := by
  let V := fun i => visits m fun k => g (point i k)
  have hxy : g x < g y := lt_of_le_of_ne (le_of_not_gt (fun e => h.1.not_gt (hr _ _ e))) hne
  have hstep (i) :
      #((V i).filter (· < g y)) = #((V i).filter (· < g x)) + if g x ∈ V i then 1 else 0 := by
    have hh : ∀ r ∈ V i, r < g y → r ≤ g x := by
      intro r hr' hl
      obtain ⟨k,-,rfl⟩ := mem_image.mp hr'
      exact le_of_not_gt fun he' => (hr _ _ he').not_ge (h.2 _ (hr _ _ hl))
    split
    · next hm =>
      have e : (V i).filter (· < g y) = insert (g x) ((V i).filter (· < g x)) := by
        ext r
        simp only [mem_filter, mem_insert]
        constructor
        · exact fun ⟨hr',hl⟩ => (hh _ hr' hl).eq_or_lt.imp_right fun hl' => ⟨hr',hl'⟩
        · rintro (rfl | ⟨hr',hl⟩)
          · exact ⟨hm,hxy⟩
          · exact ⟨hr',hl.trans hxy⟩
      rw [e, card_insert_of_notMem (by simp)]
    · next hm =>
      have e : (V i).filter (· < g y) = (V i).filter (· < g x) := by
        ext r
        simp only [mem_filter]
        exact and_congr_right fun hr' =>
          ⟨fun hl => (hh _ hr' hl).lt_of_ne (by rintro rfl; contradiction),
          fun hl => hl.trans hxy⟩
      rw [e, Nat.add_zero]
  have hc : (∑ i, w i * if g x ∈ V i then 1 else 0) = anchor w x := by
    have ho (i) (hi : g x ∈ V i) : owner x = point i 0 := by
      obtain ⟨k,-,hk⟩ := mem_image.mp hi
      exact owner_eq he hk.symm
    rcases x with ⟨i,k⟩ | x
    · rw [sum_eq_single_of_mem i (mem_univ _)]
      · have hm : g (.inl (i,k)) ∈ V i := mem_image.mpr ⟨k.val,mem_range.mpr k.isLt,
          by simp [point, min_eq_left (Nat.le_of_lt_succ k.isLt)]⟩
        rw [ite_eq_left hm, mul_one]; rfl
      · intro j _ hj
        have hm : g (.inl (i,k)) ∉ V j := by
          intro hh
          have := ho _ hh
          simp [owner,point] at this
          exact hj this.symm
        rw [ite_eq_right hm, mul_zero]
    · apply sum_eq_zero
      intro i _
      have hm : g (.inr x) ∉ V i := fun hh => by have := ho _ hh; simp [owner,point] at this
      rw [ite_eq_right hm, mul_zero]
  rw [← hc, preceding, preceding, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [← mul_add, hstep]

/-- The scaled distance from the root to a job. -/
def fromRoot (P C : ℕ) (w : Fin n → ℕ) (v : Token n m → ℕ) (x : Token n m) :=
  C * (P * leg v x + anchor w x)

/-- The scaled cost of moving from `x` to `y`, without anchors when `g` ties them. -/
def travel (P C : ℕ) (w : Fin n → ℕ) (v g : Token n m → ℕ) (x y : Token n m) :=
  C * (P * (leg v x + leg v y) + if g x = g y then 0 else anchor w x + anchor w y)

/-- If `t` refines `g`, the due time of the first job in `t` is its distance from the root. -/
theorem due_first (hr : Refines t g) (h : ∀ x, t y ≤ t x) :
    due P C w v t g y = fromRoot P C w v y := by
  have hzero : preceding g w y = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [filter_eq_empty_iff.mpr, card_empty, mul_zero]
    intro r hm hl
    obtain ⟨k, -, rfl⟩ := mem_image.mp hm
    exact (h _).not_gt (hr _ _ hl)
  simp [due, ideal, overhead, hzero, fromRoot, fun x => (h x).not_gt]

/-- In a refined exclusive order, a job is due when its predecessor is, plus the travel cost. -/
theorem due_next (ht : Function.Injective t) (he : Exclusive g) (hr : Refines t g)
    (h : Adjacent t x y) :
    due P C w v t g y = due P C w v t g x + travel P C w v g x y := by
  unfold due ideal overhead travel
  rw [prev_sum ht h]
  split
  · next e => rw [anchor_eq w (owner_eq he e)]; simp only [preceding, e]; ring
  · next e => rw [next_overhead he hr h e]; ring

end MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads
