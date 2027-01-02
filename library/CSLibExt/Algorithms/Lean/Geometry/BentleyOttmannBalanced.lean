/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.BentleyOttmannBalanced.Status
public import CSLibExt.Algorithms.Lean.Geometry.BentleyOttmannBalanced.Queue

/-!
# Streaming Bentley–Ottmann with two AVL trees

A loop iteration pops an event, updates the two trees and emits at most one point. The trace
and resource observations belong to the semantics, not to the machine. `Execution` and
`reports` describe its behavior using the list sweep; neither is called by the program.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Geometry.BentleyOttmann

open AVL

variable {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))

/-- One iteration of the two-tree sweep. In addition to the tree and scheduling operations,
charge 32 units for dispatch, the abscissa and reporting. The two arenas are disjoint, and
128 fixed words hold the registers, four local links, geometry scratch and output port.
The input occupies four real words per segment. -/
noncomputable def advance (t : AvlTree.Tree (Fin n)) (q : AvlTree.Tree (Event ℝ n)) :
    Measured (Option (Event ℝ n × Option (ℝ × ℝ) × AvlTree.Tree (Fin n) ×
      AvlTree.Tree (Event ℝ n))) :=
  let a := pop q
  match a.ret with
  | none => ⟨none, 1, 4 * n + 128 + arena t + a.peak⟩
  | some (e, rest) =>
    let b := change S t e
    let c := reschedule S rest (eventX S e) b.ret.removed b.ret.added
    ⟨some (e, reportOf e, b.ret.tree, c.ret), a.work + b.work + c.work + 32,
      4 * n + 128 + b.peak + max a.peak c.peak⟩

/-- Small-step trace of the streaming loop. An empty queue stops it. A nonempty step
observes the popped event and its immediate emission, passing only the new roots on to
the next iteration. Work adds, while the reserved words are reused. -/
inductive StreamSteps : AvlTree.Tree (Fin n) → AvlTree.Tree (Event ℝ n) →
    List (Event ℝ n) → ℕ → ℕ → Prop where
  | stop (t) : StreamSteps t .empty [] 1 (4 * n + 128 + arena t + 48)
  | step {t q e t' q' es w p}
      (move : (advance S t q).ret = some (e, reportOf e, t', q'))
      (later : StreamSteps t' q' es w p) :
      StreamSteps t q (e :: es) ((advance S t q).work + w) (max (advance S t q).peak p)

/-- Initialize the priority queue by two folds of endpoint insertions, then run the
streaming loop with an empty status. Initialization storage is released before the loop. -/
inductive StreamRun : List (Event ℝ n) → ℕ → ℕ → Prop where
  | init {events w p} (run : StreamSteps S .empty (endpoints S).ret events w p) :
      StreamRun events ((endpoints S).work + w) (max (4 * n + 128 + (endpoints S).peak) p)

/-- A complete reference execution with at most four adjacency edits per event on average.
Its `m` crossing emissions are precisely the reference reports in strictly increasing abscissa
and give all and only points on two distinct input segments. There are `2n + m` events,
at most `8192 (1 + n + m) (1 + ⌊log₂(n + 1)⌋)` operations and `1024 (1 + n)` live words. -/
def Contract (events : List (Event ℝ n)) (work peak : ℕ) : Prop :=
  let out := events.filterMap reportOf
  (∃ edits, Execution S initial events edits ∧ edits ≤ 4 * events.length) ∧
  events.length = 2 * n + out.length ∧ reports S = some out ∧
  out.Pairwise (fun p q => p.1 < q.1) ∧
  (∀ z, z ∈ out ↔ ∃ i j, i ≠ j ∧ z ∈ segment ℝ (S i).1 (S i).2 ∩ segment ℝ (S j).1 (S j).2) ∧
  work ≤ 8192 * (1 + n + out.length) * (1 + Nat.log2 (n + 1)) ∧ peak ≤ 1024 * (1 + n)

private theorem simulate (h : GeneralPosition S) {s : State ℝ n} {es : List (Event ℝ n)}
    {k : ℕ} (run : Execution S s es k) (hr : Reachable S s)
    {t : AvlTree.Tree (Fin n)} {q : AvlTree.Tree (Event ℝ n)}
    (ht : Fits t s.status) (hq : Represents S q s.queue) :
    ∃ w p, StreamSteps S t q es w p ∧ w ≤ 1 + es.length * (1536 * levels n) ∧
      p ≤ 1024 * (1 + n) := by
  induction run generalizing t q with
  | @done s empty =>
    have hq0 := hq.2.length_eq
    rw [empty, List.length_nil, AvlTree.inorder_toBinaryTree,
      ← BinarySearchTree.numNodes_eq_length_inorder] at hq0
    have hs := (bentleyOttmann_referenceSweep S h).1 s hr
    have hs' : AvlTree.size t ≤ 4 * n + 2 := by
      rw [← ht.2.2, AvlTree.inorder_toBinaryTree,
        ← BinarySearchTree.numNodes_eq_length_inorder] at hs
      unfold AvlTree.size
      omega
    have hp := arena_le ht.1 hs'
    unfold room at hp
    cases q with
    | empty => exact ⟨_, _, .stop t, by simp, by omega⟩
    | node => simp [BinaryTree.numNodes] at hq0
  | @next s e rest patch es k he hp _ ih =>
    obtain ⟨q', hpop, hq', wa, pa⟩ := pop_spec S h hr he hq
    obtain ⟨ht', rem, add, wb, pb⟩ := change_spec S h hr he hp ht
    obtain ⟨hq'', wc, pc⟩ := reschedule_spec S h hr he hp hq'
    have hr' : Reachable S ⟨patch.status, updateQueue S (eventX S e) patch rest⟩ := by
      apply Reachable.next (report := reportOf e) hr
      cases e <;> simp [step, he, hp, reportOf]
    obtain ⟨w, p, later, hw, hpk⟩ := ih hr' ht' hq''
    refine ⟨_, _, .step ?_ later, ?_, ?_⟩
    · simp only [advance, hpop, rem, add]
    · have hlev : 2 ≤ levels n := by
        have : 1 ≤ Nat.log2 (4 * n + 3) := (Nat.le_log2 (by omega)).mpr (by omega)
        unfold levels
        omega
      simp only [advance, hpop, rem, add, List.length_cons, Nat.add_mul, one_mul]
      omega
    · simp only [advance, hpop, rem, add]
      unfold room at pa pb pc
      omega

private theorem tally {m w : ℕ}
    (hw : w ≤ 240 * n * levels n + (1 + (2 * n + m) * (1536 * levels n))) :
    w ≤ 8192 * (1 + n + m) * (1 + Nat.log2 (n + 1)) := by
  have hl : levels n ≤ 2 * (1 + Nat.log2 (n + 1)) := by
    by_cases hn : n = 0
    · subst n; decide
    have ht : 1 ≤ Nat.log2 (n + 1) := (Nat.le_log2 (by omega)).mpr (by omega)
    have hu := Nat.log_mono_right (b := 2) (show 4 * n + 3 ≤ (n + 1) * 2 * 2 by omega)
    rw [Nat.log_mul_base (by decide) (by omega), Nat.log_mul_base (by decide) (by omega)] at hu
    unfold levels
    rw [Nat.log2_eq_log_two] at ht
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    omega
  apply hw.trans
  calc
    _ ≤ 4096 * (1 + n + m) * levels n := by
      have hpos : 1 ≤ levels n := by unfold levels; omega
      nlinarith
    _ ≤ 4096 * (1 + n + m) * (2 * (1 + Nat.log2 (n + 1))) := Nat.mul_le_mul_left _ hl
    _ = _ := by ring

/-- For `n` closed real plane segments in general position (nonvertical, no endpoint on
another segment, no triple intersection and distinct event points separated by abscissa),
the balanced Bentley–Ottmann sweep streams exactly the `m` intersection points in strictly
increasing abscissa. Its `2n + m` events follow the reference execution with at most four
adjacency edits per event. It uses at most `8192 (1 + n + m) (1 + ⌊log₂(n + 1)⌋)` operations
in the counted real-RAM model and `1024 (1 + n)` live words including input and paths,
excluding the emitted stream. -/
theorem bentleyOttmann_balanced (h : GeneralPosition S) :
    ∃ events work peak, StreamRun S events work peak ∧ Contract S events work peak := by
  obtain ⟨_, es, k, out, run, reports_eq, hout, len, sorted, mem⟩ :=
    bentleyOttmann_referenceSweep S h
  have he : es.filterMap reportOf = out := by
    rw [← hout]
    congr 1
  obtain ⟨hq, hw, hp⟩ := endpoints_spec S h
  obtain ⟨w, p, hr, hwork, hpeak⟩ := simulate S h run .initial
    (t := .empty) ⟨trivial, trivial, rfl⟩ hq
  refine ⟨es, _, _, .init hr, ?_⟩
  unfold Contract
  dsimp only
  rw [he]
  refine ⟨⟨k, run, run.edits_le⟩, len, reports_eq, sorted, mem, tally ?_, ?_⟩
  · rw [len] at hwork
    exact Nat.add_le_add hw hwork
  · unfold room at hp
    omega

end Cslib.Algorithms.Lean.Geometry.BentleyOttmann
