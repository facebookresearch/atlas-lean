/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.BentleyOttmannReferenceSweep
public import CSLibExt.Algorithms.Lean.Geometry.BentleyOttmannBalanced.Costs
public import Mathlib.Order.Prod.Lex.Basic

/-!
# The sweep's priority queue

The queue contains complete events. Its primary key is the abscissa, and ties are broken by
all event fields. To cancel a crossing it suffices to compute it again: of the events still
pending, precisely those with that key are removed. No table of stale events is kept.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Geometry.BentleyOttmann.AVL

open AvlTree (Valid size inorder)

variable {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))

/-- Encode an event's tag, indices and point, filling unused fields with zeroes. -/
noncomputable def tie : Event ℝ n → ℕ × ℕ × ℕ × ℝ × ℝ
  | .start i => (0, i, 0, 0, 0)
  | .finish i => (1, i, 0, 0, 0)
  | .crossing (i, j) (x, y) => (2, i, j, x, y)

private theorem tie_injective : Function.Injective (tie (n := n)) := by
  intro e f
  cases e <;> cases f <;> simp [tie, Fin.ext_iff, Prod.ext_iff]
  grind

/-- Queue order by increasing abscissa followed by the lexicographic event encoding. -/
@[instance_reducible] noncomputable def queueOrder : LinearOrder (Event ℝ n) :=
  LinearOrder.lift' (fun e => let t := tie e
    toLex (eventX S e, toLex (t.1, toLex (t.2.1, toLex (t.2.2.1, toLex t.2.2.2))))) (by
      intro e f h
      apply tie_injective
      simpa [Prod.ext_iff] using congrArg (fun t => (ofLex t).2) h)

/-- A valid event tree in the sweep's order, with exactly the entries of the given queue
up to permutation. -/
public def Represents (t : AvlTree.Tree (Event ℝ n)) (l : List (Event ℝ n)) : Prop :=
  @Valid _ (queueOrder S).toLT t ∧ (inorder t).Perm l

section Batch

variable {α : Type} [LinearOrder α]

/-- Fold insertions when `add` is true, otherwise deletions. For queue comparisons, two
segment reads and two endpoint comparisons for the primary keys, then at most eleven tests
for the six lexicographic components, fit in sixteen units. -/
def batch (add : Bool) (t : AvlTree.Tree α) (l : List α) : Measured (AvlTree.Tree α) :=
  l.foldl (fun acc k =>
    let w := edit 16 add k acc.ret
    ⟨w.ret, acc.work + w.work, max acc.peak w.peak⟩) ⟨t, 0, arena t⟩

private theorem batch_spec (add : Bool) {t : AvlTree.Tree α} (l : List α) (hv : Valid t)
    (hs : size t + (if add then l.length else 0) ≤ 4 * n + 2) :
    let w := batch add t l
    Valid w.ret ∧
      (∀ e, e ∈ w.ret ↔ if add then e ∈ l ∨ e ∈ t else e ∈ t ∧ e ∉ l) ∧
      size w.ret ≤ size t + (if add then l.length else 0) ∧
      w.work ≤ l.length * (112 * levels n) ∧ w.peak ≤ room n := by
  let op := fun (acc : Measured (AvlTree.Tree α)) k =>
    let w := edit 16 add k acc.ret
    Measured.mk w.ret (acc.work + w.work) (max acc.peak w.peak)
  suffices ∀ (q : AvlTree.Tree α) (w p : ℕ), Valid q →
      size q + (if add then l.length else 0) ≤ 4 * n + 2 → p ≤ room n →
      let r := l.foldl op ⟨q, w, p⟩
      Valid r.ret ∧ (∀ e, e ∈ r.ret ↔ if add then e ∈ l ∨ e ∈ q else e ∈ q ∧ e ∉ l) ∧
      size r.ret ≤ size q + (if add then l.length else 0) ∧
      r.work ≤ w + l.length * (112 * levels n) ∧ r.peak ≤ room n by
    simpa only [batch, op, Nat.zero_add] using
      this t 0 (arena t) hv hs (arena_le hv.2.1 (by omega))
  clear hv hs t
  induction l with
  | nil =>
    intro q w p hq _ hpar
    simp [hq, hpar]
  | cons k l ih =>
    intro q w p hq hs hpar
    let a := edit 16 add k q
    obtain ⟨va, wa, pa⟩ := edit_spec (n := n) 16 add k hq (by omega)
    have ma (e : α) : e ∈ a.ret ↔ if add then e = k ∨ e ∈ q else e ∈ q ∧ e ≠ k := by
      cases add <;> simp [a, edit, AvlTree.delete, AvlTree.mem_insert, AvlTree.mem_erase hq.1]
    have sa : size a.ret ≤ size q + (if add then 1 else 0) := by
      have hn := AvlTree.inorder_nodup va.1
      have hsize (t : AvlTree.Tree α) : size t = (inorder t).length :=
        BinarySearchTree.numNodes_eq_length_inorder
      rw [hsize, hsize]
      cases add with
      | false =>
        apply hn.length_le_of_subset
        intro e he
        exact AvlTree.mem_inorder.mpr ((ma e).mp (AvlTree.mem_inorder.mp he)).1
      | true =>
        apply hn.length_le_of_subset (l₂ := k :: inorder q)
        intro e he
        rw [List.mem_cons, AvlTree.mem_inorder]
        exact (ma e).mp (AvlTree.mem_inorder.mp he)
    have sh : size a.ret + (if add then l.length else 0) ≤
        size q + (if add then (k :: l).length else 0) := by
      cases add <;>
        simp only [Bool.false_eq_true, ite_true, ite_false, List.length_cons] at sa ⊢ <;> omega
    obtain ⟨vr, mr, sr, wr, pr⟩ := ih a.ret (w + a.work) (max p a.peak) va (sh.trans hs)
      (max_le hpar pa)
    refine ⟨vr, ?_, sr.trans sh, ?_, pr⟩
    · intro e
      rw [List.foldl_cons]
      change e ∈ (l.foldl op ⟨a.ret, w + a.work, max p a.peak⟩).ret ↔ _
      rw [mr, ma, List.mem_cons]
      split
      · rw [or_assoc, or_left_comm]
      · rw [not_or, and_assoc]
    · rw [List.foldl_cons, List.length_cons, Nat.add_mul, one_mul]
      apply wr.trans
      have ha : a.work ≤ 112 * levels n := wa
      omega

end Batch

/-- Insert all starts, then all finishes. The temporary enumeration, charged eight operations
and sixteen words per segment, does not survive initialization. -/
public noncomputable def endpoints : Measured (AvlTree.Tree (Event ℝ n)) :=
  let _ := queueOrder S
  let a := batch true .empty ((List.finRange n).map Event.start)
  let b := batch true a.ret ((List.finRange n).map Event.finish)
  ⟨b.ret, 8 * n + a.work + b.work, 16 * n + max a.peak b.peak⟩

/-- With general position the two endpoint folds give exactly the initial queue, at most
`240 * n * levels n` operations and `16 * n + room n` temporary and queue words. -/
public theorem endpoints_spec (h : GeneralPosition S) :
    Represents S (endpoints S).ret initial.queue ∧ (endpoints S).work ≤ 240 * n * levels n ∧
      (endpoints S).peak ≤ 16 * n + room n := by
  let _ := queueOrder S
  let a := (List.finRange n).map (Event.start (K := ℝ))
  let b := (List.finRange n).map (Event.finish (K := ℝ))
  have ha : a.length = n := by simp [a]
  have hb : b.length = n := by simp [b]
  obtain ⟨va, ma, sa, wa, pa⟩ := batch_spec (n := n) true a AvlTree.valid_empty
    (by simp only [AvlTree.size_empty, ite_true, ha]; omega)
  obtain ⟨vb, mb, _, wb, pb⟩ := batch_spec (n := n) true b va (by
    simp only [AvlTree.size_empty, ite_true, ha, hb] at sa ⊢; omega)
  refine ⟨⟨vb, ?_⟩, ?_, ?_⟩
  · apply (List.perm_ext_iff_of_nodup (AvlTree.inorder_nodup vb.1)
      (reachable_geometry h .initial).2.1).mpr
    intro e
    change e ∈ inorder (batch true (batch true .empty a).ret b).ret ↔ e ∈ a ++ b
    simp only [ite_true] at ma mb
    rw [AvlTree.mem_inorder, mb, ma, ← AvlTree.mem_inorder, AvlTree.inorder_empty,
      List.mem_append]
    simp only [List.not_mem_nil, or_false]
    exact or_comm
  · simp only [ha, hb] at wa wb
    change 8 * n + (batch true .empty a).work + (batch true (batch true .empty a).ret b).work ≤ _
    have hl : 1 ≤ levels n := by unfold levels; omega
    nlinarith
  · exact Nat.add_le_add_left (max_le pa pb) _

/-- Read the leftmost event, if present, and remove it by a counted leftmost deletion. -/
public def pop : AvlTree.Tree (Event ℝ n) →
    Measured (Option (Event ℝ n × AvlTree.Tree (Event ℝ n)))
  | .empty => ⟨none, 0, arena (.empty : AvlTree.Tree (Event ℝ n))⟩
  | t@(.node _ _ k _) =>
    let a := AvlTree.minDT k t
    let b := AvlTree.eraseMinT t
    ⟨some (a.ret, b.ret), a.time + b.time, arena t⟩

/-- At a reachable nonempty queue in general position the tree pops the same event as
`extractNext`, preserves representation of the remainder and uses at most `14 * levels n`
operations and `room n` words. -/
public theorem pop_spec (h : GeneralPosition S) {s : State ℝ n} (hr : Reachable S s)
    {e : Event ℝ n} {rest : List (Event ℝ n)} (he : extractNext S s.queue = some (e, rest))
    {q : AvlTree.Tree (Event ℝ n)} (hq : Represents S q s.queue) :
    ∃ q', (pop q).ret = some (e, q') ∧ Represents S q' rest ∧
      (pop q).work ≤ 14 * levels n ∧ (pop q).peak ≤ room n := by
  let _ := queueOrder S
  obtain ⟨perm, least⟩ := extractNext_spec S he
  have hein := perm.mem_iff.mp List.mem_cons_self
  have hev : e ∈ inorder q := hq.2.mem_iff.mpr hein
  have hv : Valid q := hq.1
  have hs : size q ≤ 4 * n + 2 := by
    have hlen := hq.2.length_eq
    have := (bentleyOttmann_referenceSweep S h).1 s hr
    rw [AvlTree.inorder_toBinaryTree, ← BinarySearchTree.numNodes_eq_length_inorder] at hlen
    unfold size
    omega
  have bound (d : Event ℝ n) (hne : q ≠ .empty) :
      AvlTree.minD d q = e ∧ Represents S (AvlTree.eraseMin q) rest := by
    have heq := AvlTree.inorder_eq_minD_cons_eraseMin (default := d) hne
    have hm := AvlTree.ordered_inorder hv.1
    rw [heq, List.pairwise_cons] at hm
    have hin := hq.2.mem_iff.mp (heq.symm ▸ (List.mem_cons_self (a := AvlTree.minD d q)
      (l := inorder (AvlTree.eraseMin q))))
    have hmin : AvlTree.minD d q = e := by
      rw [heq, List.mem_cons] at hev
      rcases hev with hsame | hin'
      · exact hsame.symm
      have hlt := hm.1 e hin'
      have no : ¬ eventX S e < eventX S (AvlTree.minD d q) := by
        intro hx
        apply (not_lt_of_gt hlt)
        exact Prod.Lex.toLex_lt_toLex.mpr (.inl hx)
      exact (reachable_geometry h hr).2.2.1 _ hin _ hein (le_antisymm (not_lt.mp no) (least _ hin))
    refine ⟨hmin, AvlTree.valid_deleteMin hv, ?_⟩
    have hl := hq.2.trans perm.symm
    rw [heq, hmin] at hl
    exact hl.cons_inv
  have htime (d : Event ℝ n) :
      (AvlTree.minDT d q).time + (AvlTree.eraseMinT q).time ≤ 14 * levels n := by
    have := AvlTree.time_minDT_le d hv.2.1
    have := AvlTree.time_eraseMinT_le hv.2.1
    have := height_le hv.2.1 hv.2.2 hs
    omega
  cases q with
  | empty => simp at hev
  | node a l k r =>
    obtain ⟨hk, hrest⟩ := bound k (by simp)
    exact ⟨_, by simp only [pop, AvlTree.ret_minDT, hk, AvlTree.ret_eraseMinT],
      hrest, htime k, arena_le hv.2.1 hs⟩

private theorem cancel_iff {rest : List (Event ℝ n)} {x : ℝ}
    (hs : CrossingQueueSound S rest) (hl : ∀ e ∈ rest, x < eventX S e)
    (keys : List (Fin n × Fin n)) {e : Event ℝ n} (he : e ∈ rest) :
    e ∉ keys.filterMap (schedule S x) ↔ keepEvent keys e = true := by
  let test := fun (ij : Fin n × Fin n) => schedule S x ij
  have key (k : Fin n × Fin n) (hk : test k = some e) : e.crossingKey = some k := by
    unfold test schedule at hk
    cases hz : crossingPoint S k.1 k.2 with
    | none => simp [hz] at hk
    | some z =>
      simp only [hz, Option.bind_some] at hk
      split at hk
      · rw [← Option.some.inj hk]; rfl
      · contradiction
  rw [List.mem_filterMap]
  cases e with
  | start i =>
    exact iff_of_true (fun ⟨k, _, hk⟩ => by cases key k hk) rfl
  | finish i =>
    exact iff_of_true (fun ⟨k, _, hk⟩ => by cases key k hk) rfl
  | crossing ij z =>
    have hx : x < z.1 := hl _ he
    have hsch : schedule S x ij = some (.crossing ij z) := by simp [schedule, hs ij z he, hx]
    have hkeep : keepEvent keys (.crossing ij z) = true ↔ ij ∉ keys := by simp [keepEvent]
    rw [hkeep]
    constructor
    · exact fun ha hin => ha ⟨ij, hin, hsch⟩
    · rintro hnot ⟨k, hk, heq⟩
      exact hnot ((Option.some.inj (show some ij = some k from key k heq)).symm ▸ hk)

/-- Delete scheduled crossings of broken links, then insert those of new links. Each link
is charged 64 operations whether or not a tree edit follows. Two segment reads, two endpoint
comparisons, two slopes, three heights, two subtractions and a division for the intersection,
and six tests (slopes, intervals and future) use at most 37 units. The rest cover generating
and traversing the local lists. -/
public noncomputable def reschedule (q : AvlTree.Tree (Event ℝ n)) (x : ℝ)
    (removed added : List (Fin n × Fin n)) : Measured (AvlTree.Tree (Event ℝ n)) :=
  let _ := queueOrder S
  let a := batch false q (removed.filterMap (schedule S x))
  let b := batch true a.ret (added.filterMap (schedule S x))
  ⟨b.ret, 64 * (removed.length + added.length) + a.work + b.work, max a.peak b.peak⟩

/-- For an extraction and patch at a reachable state in general position, rescheduling on
a tree representing the remainder gives the reference queue up to permutation. It costs at
most `256 + 448 * levels n` operations and uses at most `room n` queue words. -/
public theorem reschedule_spec (h : GeneralPosition S) {s : State ℝ n} (hr : Reachable S s)
    {e : Event ℝ n} {rest : List (Event ℝ n)} {patch : Patch n}
    (he : extractNext S s.queue = some (e, rest)) (hp : statusPatch S s.status e = some patch)
    {q : AvlTree.Tree (Event ℝ n)} (hq : Represents S q rest) :
    let w := reschedule S q (eventX S e) patch.removed patch.added
    Represents S w.ret (updateQueue S (eventX S e) patch rest) ∧
      w.work ≤ 256 + 448 * levels n ∧ w.peak ≤ room n := by
  let _ := queueOrder S
  let x := eventX S e
  let del := patch.removed.filterMap (schedule S x)
  let ins := patch.added.filterMap (schedule S x)
  obtain ⟨hrm, had⟩ := statusPatch_edit_bound S hp
  have hd : del.length ≤ 2 := (List.length_filterMap_le _ _).trans hrm
  have hi : ins.length ≤ 2 := (List.length_filterMap_le _ _).trans had
  obtain ⟨perm, least⟩ := extractNext_spec S he
  have hsize : size q ≤ 4 * n := by
    have hlen := hq.2.length_eq
    have hs := (bentleyOttmann_referenceSweep S h).1 s hr
    have hrest := perm.length_eq
    rw [List.length_cons] at hrest
    rw [AvlTree.inorder_toBinaryTree, ← BinarySearchTree.numNodes_eq_length_inorder] at hlen
    unfold size
    omega
  obtain ⟨va, ma, sa, wa, pa⟩ := batch_spec (n := n) false del (t := q) hq.1
    (by simp only [Bool.false_eq_true, ite_false]; omega)
  simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at ma sa
  obtain ⟨vb, mb, _, wb, pb⟩ := batch_spec (n := n) true ins va (by simp only [ite_true]; omega)
  simp only [ite_true] at mb
  refine ⟨⟨vb, ?_⟩, ?_, max_le pa pb⟩
  · have hr' : Reachable S ⟨patch.status, updateQueue S x patch rest⟩ := by
      apply Reachable.next (report := match e with | .crossing _ z => some z | _ => none) hr
      cases e <;> simp [step, he, hp, x]
    obtain ⟨_, nodup, inj, sound, _⟩ := reachable_geometry h hr
    have hin (f : Event ℝ n) (hf : f ∈ rest) : f ∈ s.queue :=
      perm.mem_iff.mp (List.mem_cons_of_mem _ hf)
    have later (f : Event ℝ n) (hf : f ∈ rest) : x < eventX S f := by
      apply lt_of_le_of_ne (least _ (hin f hf))
      intro heq
      have hef := inj _ (perm.mem_iff.mp List.mem_cons_self) _ (hin f hf) heq
      exact (List.nodup_cons.mp (perm.nodup_iff.mpr nodup)).1 (hef.symm ▸ hf)
    have good : CrossingQueueSound S rest := fun k z hz => sound k z (hin _ hz)
    apply (List.perm_ext_iff_of_nodup (AvlTree.inorder_nodup vb.1)
      (reachable_geometry h hr').2.1).mpr
    intro f
    change f ∈ inorder (batch true (batch false q del).ret ins).ret ↔
      f ∈ rest.filter (keepEvent patch.removed) ++ ins
    rw [AvlTree.mem_inorder, mb, ma, ← AvlTree.mem_inorder, hq.2.mem_iff,
      List.mem_append, List.mem_filter, or_comm]
    exact or_congr (and_congr_right fun hf => cancel_iff S good later _ hf) Iff.rfl
  · change 64 * (patch.removed.length + patch.added.length) + (batch false q del).work +
        (batch true (batch false q del).ret ins).work ≤ _
    have := wa.trans (Nat.mul_le_mul_right _ hd)
    have := wb.trans (Nat.mul_le_mul_right _ hi)
    omega

end Cslib.Algorithms.Lean.Geometry.BentleyOttmann.AVL
