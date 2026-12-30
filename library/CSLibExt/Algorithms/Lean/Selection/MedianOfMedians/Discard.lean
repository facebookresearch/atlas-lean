/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Basic

/-! # Column-count bounds for median-of-medians selection -/

@[expose] public section

set_option autoImplicit false
universe u
namespace Cslib.Algorithms.Lean.TimeM

/-- **Counts below a value and at it.** In a linear order, the number of entries $y \le v$ of a list
is the number of entries $y < v$ plus the number of entries equal to $v$. -/
private theorem medianOfMedians_countP_le_split {α : Type u} [LinearOrder α] (v : α) (l : List α) :
    l.countP (fun y => decide (y ≤ v)) = l.countP (fun y => decide (y < v)) + l.count v := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rcases lt_trichotomy a v with h | rfl | h <;> grind

/-- **Medians are drawn from their groups.** Let `gs` be a list of lists and `ms` a list of the
same length, over a type with decidable equality, and suppose that each entry of `ms` belongs to
the list at the same position in `gs`. Then no value occurs in `ms` more often than in the
concatenation of `gs`. -/
private theorem medianOfMedians_count_medians_le {α : Type u} [DecidableEq α]
    {gs : List (List α)} {ms : List α} (h : List.Forall₂ (fun g x => x ∈ g) gs ms) (v : α) :
    ms.count v ≤ gs.flatten.count v := by
  induction h with
  | nil => simp
  | @cons g x gs ms hgx _ ih =>
    rw [List.flatten_cons, List.count_append, List.count_cons]
    split
    · have := List.count_pos_iff.2 (beq_iff_eq.1 ‹_› ▸ hgx)
      omega
    · omega

/-- **Full groups contribute three entries each.** Let `gs` be a list of lists and `ms` a list of
the same length, and suppose that every list in `gs` except possibly the last has length five.
Suppose also that, whenever an entry of `ms` satisfies `q` and the list at the same position in
`gs` has length five, that list has at least three entries satisfying `q`. Then three times the
number of entries of `ms` satisfying `q` is at most three more than the number of entries of the
concatenation of `gs` satisfying `q`. -/
private theorem medianOfMedians_three_mul_countP_le {α : Type u} (q : α → Bool)
    {gs : List (List α)} {ms : List α}
    (h : List.Forall₂ (fun g x => g.length = 5 → q x = true → 3 ≤ g.countP q) gs ms)
    (hfull : ∀ g ∈ gs.dropLast, g.length = 5) :
    3 * ms.countP q ≤ gs.flatten.countP q + 3 := by
  induction h with
  | nil => simp
  | @cons g x gs ms hgx hrest ih =>
    rw [List.flatten_cons, List.countP_append, List.countP_cons]
    cases hrest with
    | nil => simp only [List.countP_nil]; split <;> omega
    | cons _ _ =>
      have hg := hgx (hfull g (by simp))
      have := ih fun g' hg' => hfull g' (by simp [hg'])
      split
      · have := hg ‹_›; omega
      · omega

/-- **Discard bounds for a lower and an upper set.** Over a linear order, let `groups` be a list of
lists and `medians` a list of the same length, and suppose that every list in `groups` except
possibly the last has length five. Suppose also that, for each entry $x$ of `medians` and the list
$g$ at the same position in `groups`, at most $\lfloor (|g| - 1) / 2 \rfloor$ entries of $g$ are
less than $x$ and more than $\lfloor (|g| - 1) / 2 \rfloor$ entries of $g$ are at most $x$, where
$|g|$ is the length of $g$ and $|g| - 1$ is read as $0$ when $g$ is empty. Let `low` and `up` be
predicates such that, whenever $y \le z$, `low` holds at $y$ if it holds at $z$, and `up` holds at
$z$ if it holds at $y$. Then for each of the two predicates, three times the number of entries of
`medians` satisfying it is at most three more than the number of entries of the concatenation of
`groups` satisfying it. -/
private theorem medianOfMedians_three_mul_countP_medians_le {α : Type u} [LinearOrder α]
    {groups : List (List α)} {medians : List α} (low up : α → Bool)
    (hfull : ∀ group ∈ groups.dropLast, group.length = 5)
    (h : List.Forall₂ (fun group x =>
      group.countP (fun y => decide (y < x)) ≤ (group.length - 1) / 2 ∧
      (group.length - 1) / 2 < group.countP (fun y => decide (y ≤ x))) groups medians)
    (hlow : ∀ y z, y ≤ z → low z = true → low y = true)
    (hup : ∀ y z, y ≤ z → up y = true → up z = true) :
    3 * medians.countP low ≤ groups.flatten.countP low + 3 ∧
      3 * medians.countP up ≤ groups.flatten.countP up + 3 := by
  refine ⟨medianOfMedians_three_mul_countP_le low (h.imp fun g x hgx hlen hx => ?_) hfull,
    medianOfMedians_three_mul_countP_le up (h.imp fun g x hgx hlen hx => ?_) hfull⟩
  · have := List.countP_mono_left (l := g) fun y _ hy => hlow y x (of_decide_eq_true hy) hx
    omega
  · have := List.countP_mono_left (l := g) fun y _ hy => hup x y (of_decide_eq_true hy) hx
    have := List.length_eq_countP_add_countP (fun y => decide (x ≤ y)) (l := g)
    simp only [decide_eq_true_eq, not_le] at this
    omega

/-! ### Main discard bounds -/

theorem medianOfMedians_weak_discard_bound {α : Type u} [LinearOrder α]
    (groups : List (List α)) (medians : List α) (pivot : α) :
    groups.length = (groups.flatten.length + 4) / 5 →
    (∀ group ∈ groups.dropLast, group.length = 5) →
    List.Forall₂ (fun group x => x ∈ group ∧
      group.countP (fun y => decide (y < x)) ≤ (group.length - 1) / 2 ∧
      (group.length - 1) / 2 < group.countP (fun y => decide (y ≤ x))) groups medians →
    (medians.countP (fun y => decide (y < pivot)) ≤ medians.length / 2 ∧
      medians.length / 2 < medians.countP (fun y => decide (y ≤ pivot))) →
    3 * ((groups.flatten.length + 9) / 10 - 2) ≤
        groups.flatten.countP (fun y => decide (y ≤ pivot)) ∧
      3 * ((groups.flatten.length + 9) / 10 - 2) ≤
        groups.flatten.countP (fun y => decide (pivot ≤ y)) := by
  intro h1 h3 h4 h5
  have hmlen := h4.length_eq
  have hcompl := List.length_eq_countP_add_countP (fun y => decide (pivot ≤ y)) (l := medians)
  simp only [decide_eq_true_eq, not_le] at hcompl
  have hsum := medianOfMedians_three_mul_countP_medians_le (fun y => decide (y ≤ pivot))
    (fun y => decide (pivot ≤ y)) h3 (h4.imp fun _ _ hgx => hgx.2)
    (by simpa using fun _ _ => le_trans) (by simpa using fun _ _ hyz hy => hy.trans hyz)
  omega

theorem medianOfMedians_strict_discard_bound {α : Type u} [LinearOrder α]
    (groups : List (List α)) (medians : List α) (pivot : α) :
    groups.length = (groups.flatten.length + 4) / 5 →
    (∀ group ∈ groups.dropLast, group.length = 5) →
    List.Forall₂ (fun group x => x ∈ group ∧
      group.countP (fun y => decide (y < x)) ≤ (group.length - 1) / 2 ∧
      (group.length - 1) / 2 < group.countP (fun y => decide (y ≤ x))) groups medians →
    (medians.countP (fun y => decide (y < pivot)) ≤ medians.length / 2 ∧
      medians.length / 2 < medians.countP (fun y => decide (y ≤ pivot))) →
    groups.flatten.Nodup →
    3 * ((groups.flatten.length + 9) / 10 - 2) ≤
        groups.flatten.countP (fun y => decide (y < pivot)) ∧
      3 * ((groups.flatten.length + 9) / 10 - 2) ≤
        groups.flatten.countP (fun y => decide (pivot < y)) := by
  intro h1 h3 h4 h5 h6
  have hmlen := h4.length_eq
  have hcompl := List.length_eq_countP_add_countP (fun y => decide (pivot < y)) (l := medians)
  simp only [decide_eq_true_eq, not_lt] at hcompl
  have hsplit := medianOfMedians_countP_le_split pivot medians
  have hone := (medianOfMedians_count_medians_le (h4.imp fun _ _ hgx => hgx.1) pivot).trans
    (List.nodup_iff_count_le_one.1 h6 pivot)
  have hsum := medianOfMedians_three_mul_countP_medians_le (fun y => decide (y < pivot))
    (fun y => decide (pivot < y)) h3 (h4.imp fun _ _ hgx => hgx.2)
    (by simpa using fun _ _ => lt_of_le_of_lt) (by simpa using fun _ _ hyz hy => hy.trans_le hyz)
  omega

end Cslib.Algorithms.Lean.TimeM
