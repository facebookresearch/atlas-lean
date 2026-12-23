/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SortingByTranspositionsDefs

/-!
# Projection of a sorting sequence

Applying a filter-map to the interior entries projects a path of adjacent block exchanges without
increasing its length. If the filter-map sends the old sorted interior to the new sorted interior,
the projected path also sorts the new framed permutation within the original move budget.

## References

* [T. Hartman and R. Shamir, *A simpler and faster 1.5-approximation algorithm for sorting
  by transpositions*
(§2.3, Lemmas 5–6)][hartmanShamir2006transpositions].
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph

open MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions

private inductive BlockPath {α : Type*} : List α → List α → ℕ → Prop where
  | refl (w) : BlockPath w w 0
  | step (a b c d) {t m} (tail : BlockPath (a ++ c ++ b ++ d) t m) :
    BlockPath (a ++ b ++ c ++ d) t (m + 1)

private theorem BlockPath.filterMap {α β : Type*} {s t : List α} {m : ℕ} (h : BlockPath s t m)
    (f : α → Option β) : BlockPath (s.filterMap f) (t.filterMap f) m := by
  induction h with
  | refl w => exact .refl _
  | step a b c d _ ih =>
    simp only [List.filterMap_append] at ih ⊢
    exact .step _ _ _ _ ih

/-- An interior word with its left and right framing entries. -/
abbrev Frame (x y : ℕ) (w : List ℕ) := x :: (w ++ [y])
private abbrev Cut3 := ℕ × ℕ × ℕ
private abbrev Apply3 (w : List ℕ) (o : Cut3) := transposition w o.1 o.2.1 o.2.2
private def Legal3 (n : ℕ) (o : Cut3) : Prop :=
  0 < o.1 ∧ o.1 < o.2.1 ∧ o.2.1 < o.2.2 ∧ o.2.2 ≤ n + 1

private theorem transpose_blocks (a b c d : List ℕ) :
    transposition (a ++ (b ++ (c ++ d))) a.length (a.length + b.length)
      (a.length + b.length + c.length) = a ++ (c ++ (b ++ d)) := by
  have d₂ := List.drop_left (l₁ := a ++ b) (l₂ := c ++ d)
  have d₃ := List.drop_left (l₁ := a ++ b ++ c) (l₂ := d)
  simp only [List.length_append, List.append_assoc] at d₂ d₃
  rw [← Nat.add_assoc] at d₃
  simp [transposition, d₂, d₃]

private def triple (a b c : List ℕ) : Cut3 :=
  (a.length + 1, a.length + 1 + b.length, a.length + 1 + b.length + c.length)

private theorem transpose_frame (x y : ℕ) (a b c d : List ℕ) :
    Apply3 (Frame x y (a ++ b ++ c ++ d)) (triple a b c) = Frame x y (a ++ c ++ b ++ d) := by
  simpa only [triple, Apply3, Frame, List.length_cons, List.cons_append, List.append_assoc] using
    transpose_blocks (x :: a) b c (d ++ [y])

private theorem BlockPath.toCuts {w t : List ℕ} {m : ℕ} (h : BlockPath w t m) (x y : ℕ) :
    ∃ ops : List Cut3, ops.length ≤ m ∧ (∀ o ∈ ops, Legal3 w.length o) ∧
      ops.foldl Apply3 (Frame x y w) = Frame x y t := by
  induction h with
  | refl w => exact ⟨[], by simp, by simp, rfl⟩
  | step a b c d _ ih =>
    obtain ⟨ops, hm, hleg, hsort⟩ := ih
    have len : (a ++ b ++ c ++ d).length = (a ++ c ++ b ++ d).length := by
      simp only [List.length_append]; omega
    rw [← len] at hleg
    by_cases hb : b = []
    · exact ⟨ops, by omega, hleg, by simpa [hb] using hsort⟩
    by_cases hc : c = []
    · exact ⟨ops, by omega, hleg, by simpa [hc] using hsort⟩
    refine ⟨triple a b c :: ops, by simpa only [List.length_cons] using Nat.succ_le_succ hm, ?_, ?_⟩
    · intro o ho
      rcases List.mem_cons.1 ho with rfl | ho
      · have hbp := List.length_pos_iff.mpr hb
        have hcp := List.length_pos_iff.mpr hc
        simp only [Legal3, triple, List.length_append]
        omega
      · exact hleg o ho
    · simpa only [List.foldl_cons, transpose_frame] using hsort

private theorem split_at_cut {w : List ℕ} {o : Cut3} (ho : Legal3 w.length o) :
    ∃ a b c d, a ++ b ++ c ++ d = w ∧ triple a b c = o := by
  obtain ⟨i, j, k⟩ := o
  obtain ⟨hi, hij, hjk, hk⟩ := ho
  dsimp only at hi hij hjk hk
  let a := w.take (i - 1)
  let u := w.drop (i - 1)
  let b := u.take (j - i)
  let v := u.drop (j - i)
  let c := v.take (k - j)
  let d := v.drop (k - j)
  refine ⟨a, b, c, d, ?_, ?_⟩
  · simp only [List.append_assoc, a, b, c, d, u, v, List.take_append_drop]
  · simp only [triple, a, b, c, u, v, List.length_take, List.length_drop, Prod.mk.injEq]
    omega

private theorem path_of_cuts (ops : List Cut3) (x y : ℕ) {w t : List ℕ}
    (hleg : ∀ o ∈ ops, Legal3 w.length o) (hs : ops.foldl Apply3 (Frame x y w) = Frame x y t) :
    BlockPath w t ops.length := by
  induction ops generalizing w with
  | nil =>
    have he : w = t := List.append_cancel_right (List.cons.inj hs).2
    exact he ▸ BlockPath.refl _
  | cons o ops ih =>
    obtain ⟨a, b, c, d, rfl, rfl⟩ := split_at_cut (hleg o List.mem_cons_self)
    have len : (a ++ c ++ b ++ d).length = (a ++ b ++ c ++ d).length := by
      simp only [List.length_append]; omega
    apply BlockPath.step
    apply ih
    · intro v hv
      rw [len]
      exact hleg v (List.mem_cons_of_mem _ hv)
    · simpa only [List.foldl_cons, transpose_frame] using hs

private theorem range_frame (n : ℕ) : List.range (n + 2) = Frame 0 (n + 1) (List.range' 1 n) := by
  rw [List.range_succ, List.range_eq_range']
  rfl

/-- If filtering the identity interior gives the new identity interior, filtering the original
interior costs no additional sorting moves. The two framing entries are kept separately. -/
theorem feasible_filterMap_interior (f : ℕ → Option ℕ) {w : List ℕ} {m : ℕ}
    (hf : (List.range' 1 w.length).filterMap f = List.range' 1 (w.filterMap f).length)
    (hs : SortingByTranspositionsFeasible (0 :: (w ++ [w.length + 1]), m)) :
    SortingByTranspositionsFeasible (0 :: (w.filterMap f ++ [(w.filterMap f).length + 1]), m) := by
  obtain ⟨ops, hm, hleg, hsort⟩ := hs
  have frameLen (u : List ℕ) : (Frame 0 (u.length + 1) u).length = u.length + 2 := by simp [Frame]
  change ops.foldl Apply3 (Frame 0 (w.length + 1) w) =
      List.range (Frame 0 (w.length + 1) w).length at hsort
  rw [frameLen, range_frame] at hsort
  have ok (o : Cut3) (ho : o ∈ ops) : Legal3 w.length o := by
    have h := hleg o ho
    change 0 < o.1 ∧ o.1 < o.2.1 ∧ o.2.1 < o.2.2 ∧ o.2.2 ≤
        (Frame 0 (w.length + 1) w).length - 1 at h
    simpa only [frameLen, show w.length + 2 - 1 = w.length + 1 by omega, Legal3] using h
  have path := (path_of_cuts ops _ _ ok hsort).filterMap f
  rw [hf] at path
  obtain ⟨out, hsize, hvalid, hend⟩ := path.toCuts 0 ((w.filterMap f).length + 1)
  refine ⟨out, hsize.trans hm, ?_, ?_⟩
  · intro o ho
    change 0 < o.1 ∧ o.1 < o.2.1 ∧ o.2.1 < o.2.2 ∧ o.2.2 ≤ (Frame 0 _ (w.filterMap f)).length - 1
    simpa only [frameLen, show (w.filterMap f).length + 2 - 1 = (w.filterMap f).length + 1 by omega,
      Legal3] using hvalid o ho
  · change _ = List.range (Frame 0 _ (w.filterMap f)).length
    rw [frameLen, range_frame]
    exact hend

private def projectEntry (r x : ℕ) : Option ℕ :=
  if x < r then some x else if x = r then none else some (x - 1)

/-- Relabel an old entry when the new entry `r` is inserted into the value order. -/
def liftEntry (r x : ℕ) : ℕ := if x < r then x else x + 1

private theorem project_lift (r x : ℕ) : projectEntry r (liftEntry r x) = some x := by
  unfold projectEntry liftEntry
  split_ifs <;> simp_all <;> omega

private theorem project_lift_map (r : ℕ) (w : List ℕ) :
    (w.map (liftEntry r)).filterMap (projectEntry r) = w := by
  induction w with
  | nil => rfl
  | cons x w ih => simp [project_lift, ih]

private theorem project_prefix (r n : ℕ) (h : n < r) :
    (List.range' 1 n).filterMap (projectEntry r) = List.range' 1 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_1_concat, List.filterMap_append, ih (by omega)]
    simp [projectEntry, show 1 + n < r by omega]

private theorem project_id (r n : ℕ) (hr : 0 < r) (hn : r ≤ n + 1) :
    (List.range' 1 (n + 1)).filterMap (projectEntry r) = List.range' 1 n := by
  by_cases h : r = n + 1
  · subst r
    rw [List.range'_1_concat, List.filterMap_append, project_prefix _ _ (by omega)]
    simp [projectEntry, Nat.add_comm]
  · cases n with
    | zero => omega
    | succ n =>
      rw [List.range'_1_concat, List.filterMap_append, project_id r n hr (by omega)]
      rw [List.range'_1_concat]
      simp [projectEntry, show ¬1 + (n + 1) < r by omega, show 1 + (n + 1) ≠ r by omega]
      omega

/-- Inserting a single new label and increasing all labels from that value on does not decrease
sorting distance. In particular, a move budget for the larger permutation also sorts the smaller.
The insertion position is the break between `a` and `b`. -/
theorem feasible_of_inserted_entry (a b : List ℕ) (r m : ℕ) (hr : 0 < r)
    (hr' : r ≤ (a ++ b).length + 1)
    (hs : SortingByTranspositionsFeasible
      (0 :: ((a.map (liftEntry r) ++ r :: b.map (liftEntry r)) ++ [(a ++ b).length + 2]), m)) :
    SortingByTranspositionsFeasible (0 :: ((a ++ b) ++ [(a ++ b).length + 1]), m) := by
  let w := a.map (liftEntry r) ++ r :: b.map (liftEntry r)
  have hw : w.length = (a ++ b).length + 1 := by simp [w, Nat.add_assoc]
  have hw' : w.filterMap (projectEntry r) = a ++ b := by
    simp only [w, List.filterMap_append, project_lift_map, List.filterMap_cons,
      projectEntry, lt_irrefl, ↓reduceIte]
  have hs' : SortingByTranspositionsFeasible (0 :: (w ++ [w.length + 1]), m) := by
    simpa only [hw] using hs
  have hp := feasible_filterMap_interior (projectEntry r) (w := w)
    (by rw [hw, hw']; exact project_id r _ hr hr') hs'
  simpa only [hw'] using hp

end WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph
