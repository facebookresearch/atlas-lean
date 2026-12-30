/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Kosaraju
public import Std.Data.HashMap.Lemmas
import CSLibExt.Algorithms.Lean.Graph.DirectedAdjacency.SimpleGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Adjacency tables and counted searches for fair CTL

The input rows, valuation and fairness predicates are tables indexed by identifiers.
We charge one unit per table access,
identifier comparison, Boolean operation, list cell or abstract DFS transition. The counters
are conservative: a scan can pay for its whole input even if it stops early. The counters
measure the algorithm, not the instrumentation that computes the counters. Hash maps and
sets implement tables; the bound is in table operations, not comparisons in hash buckets.

In particular the transpose used at run time is not the specification's per-target filter.
We traverse sources in reverse order, inserting each source at most once into each of its
destination buckets. All entries for the same source are processed together, so a single
head test suffices even for nonconsecutive repeats in a row.
-/

@[expose] public section

namespace Cslib.CTL.Fair.Linear

open Algorithms.Lean Algorithms.Lean.DepthFirstSearch BuchiKosarajuEmptiness

variable {V : Type} (g : DirectedAdjacency V)

/-- One plus the numbers of vertices and adjacency entries, counting repetitions. -/
def volume : ℕ := 1 + g.vertices.length + g.adjacencyEntryCount

variable [DecidableEq V] [Hashable V]

/-- Store one value per vertex. The fallback is used only on a missing key. Inline at
the call site so the lookup closure captures the filled map, not the function building it. -/
@[macro_inline] def table {β : Type} (fallback : β) (f : V → β) : V → β :=
  let t := g.vertices.foldr (fun v (a : Std.HashMap V β) => a.insert v (f v)) ∅
  fun v => t.getD v fallback

/-- The complete vertex list makes every lookup in `table` return the supplied value. -/
theorem table_eq {β : Type} (fallback : β) (f : V → β) : table g fallback f = f := by
  funext v
  have h := g.vertices_complete v
  unfold table
  generalize g.vertices = xs at h ⊢
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.foldr_cons, Std.HashMap.getD_insert, beq_iff_eq]
    split
    · subst x
      rfl
    · exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm ‹x ≠ v›))

/-- Keep the enumeration, storing just the edges whose source passes `p` and target passes `q`.
The order and multiplicity of retained entries are unchanged. -/
def masked (p q : V → Bool) : DirectedAdjacency V :=
  { g with adjacency := table g [] fun v => if p v then (g.adjacency v).filter q else [] }

/-- An edge survives the two tests exactly when both endpoints pass their respective tests. -/
theorem edge_masked (p q : V → Bool) {x y : V} :
    (masked g p q).Edge x y ↔ g.Edge x y ∧ p x = true ∧ q y = true := by
  cases hp : p x <;> simp [DirectedAdjacency.Edge, masked, table_eq, hp]

/-- Prepend `v` to bucket `w` unless it is already the head. -/
def push (v : V) (a : Std.HashMap V (List V)) (w : V) : Std.HashMap V (List V) :=
  let row := a.getD w []
  if row.head? = some v then a else a.insert w (v :: row)

private theorem push_fold (v : V) (xs : List V) (a : Std.HashMap V (List V)) (w : V) :
    (xs.foldl (push v) a).getD w [] =
      if w ∈ xs ∧ (a.getD w []).head? ≠ some v then v :: a.getD w [] else a.getD w [] := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    by_cases h : x = w
    · subst x
      by_cases hh : (a.getD w []).head? = some v <;> simp [push, hh]
    · by_cases hh : (a.getD x []).head? = some v <;>
        simp [push, hh, Std.HashMap.getD_insert, h, Ne.symm h]

/-- Accumulate reverse rows for the given source list, processing sources right to left. -/
def buckets (xs : List V) : Std.HashMap V (List V) :=
  xs.foldr (fun v a => (g.adjacency v).foldl (push v) a) ∅

private theorem buckets_eq (xs : List V) (h : xs.Nodup) (w : V) :
    (buckets g xs).getD w [] = xs.filter (fun v => decide (w ∈ g.adjacency v)) := by
  induction xs with
  | nil => simp [buckets]
  | cons v vs ih =>
    obtain ⟨hv, ht⟩ := List.nodup_cons.mp h
    change ((g.adjacency v).foldl (push v) (buckets g vs)).getD w [] = _
    rw [push_fold, ih ht]
    have fresh : (vs.filter (fun u => decide (w ∈ g.adjacency u))).head? ≠ some v :=
      fun he => hv (List.mem_filter.mp (List.mem_of_mem_head? he)).1
    simp only [fresh, ne_eq, not_false_eq_true, and_true, List.filter_cons, decide_eq_true_eq]

/-- Materialize a transpose and charge initialization, six operations per source and eight
per outgoing entry for scanning, looking up the bucket, testing its head and prepending. -/
def reverseC : DirectedAdjacency V × ℕ :=
  let t := buckets g g.vertices
  ({ g with adjacency := fun v => t.getD v [] },
    6 + 6 * g.vertices.length + 8 * g.adjacencyEntryCount)

omit [Hashable V] in
private theorem transpose_entries :
    g.transpose.adjacencyEntryCount ≤ g.adjacencyEntryCount := by
  let _ := Fintype.ofList g.vertices g.vertices_complete
  rw [DirectedAdjacency.adjacencyEntryCount_eq_sum, DirectedAdjacency.adjacencyEntryCount_eq_sum]
  have h (v : V) : (g.transpose.adjacency v).length =
      ∑ u : V, if v ∈ g.adjacency u then 1 else 0 := by
    have nd : (g.transpose.adjacency v).Nodup := g.vertices_nodup.filter _
    rw [← List.toFinset_card_of_nodup nd]
    have he : (g.transpose.adjacency v).toFinset =
        Finset.univ.filter (fun u => v ∈ g.adjacency u) := by
      ext u
      simp [DirectedAdjacency.transpose, g.vertices_complete]
    rw [he, Finset.card_filter]
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro u _
  rw [← Finset.card_filter]
  have he : Finset.univ.filter (fun v => v ∈ g.adjacency u) = (g.adjacency u).toFinset := by
    ext v
    simp
  rw [he]
  exact List.toFinset_card_le _

/-- The stored reverse graph is the ordered list transpose. Neither masking nor transposing
increases the input volume. The two scans together cost at most sixteen times that volume,
charging eight per source and four per entry, plus setup, for the forward mask. -/
theorem views_spec (p q : V → Bool) :
    let h := masked g p q
    (reverseC h).1 = h.transpose ∧ volume h ≤ volume g ∧ volume h.transpose ≤ volume g ∧
      (8 + 8 * g.vertices.length + 4 * g.adjacencyEntryCount) + (reverseC h).2 ≤ 16 * volume g := by
  let h := masked g p q
  have he : h.adjacencyEntryCount ≤ g.adjacencyEntryCount := by
    apply List.sum_le_sum (l := g.vertices) (f := fun v => (h.adjacency v).length)
      (g := fun v => (g.adjacency v).length)
    intro v _
    simp only [h, masked, table_eq]
    split
    · exact List.length_filter_le _ _
    · exact Nat.zero_le _
  have ht := transpose_entries h
  have hr : (reverseC h).1 = h.transpose := by
    have eq : (fun v => (buckets h h.vertices).getD v []) = h.transpose.adjacency :=
      funext (buckets_eq h h.vertices h.vertices_nodup)
    simp only [reverseC, eq]
    rfl
  refine ⟨hr, ?_⟩
  change volume h ≤ volume g ∧ volume h.transpose ≤ volume g ∧
    8 + 8 * g.vertices.length + 4 * g.adjacencyEntryCount +
      (6 + 6 * h.vertices.length + 8 * h.adjacencyEntryCount) ≤ 16 * volume g
  unfold volume
  rw [show h.transpose.vertices = g.vertices from rfl, show h.vertices = g.vertices from rfl]
  omega

/-- DFS with the transition count from `dfs_exact_steps` charged fourfold to cover
frame processing: one unit per transition, one for the initial entry or adjacency lookup
and two for producing and appending the corresponding frame. Also charge for setup,
initial frames and the three output reversals. -/
def passC (roots : List V) : Traversal V × ℕ :=
  let d := dfs g roots
  let n := roots.length + d.preorder.length + (d.preorder.map fun v => (g.adjacency v).length).sum
  (d, 4 + 2 * roots.length + 4 * n +
    2 * (d.preorder.length + d.postorder.length + d.parents.length))

private theorem pass_spec (roots : List V) (hr : roots.Nodup) :
    let d := passC g roots
    d.2 ≤ 16 * volume g ∧ ∃ (s : Internal.Machine V) (n : ℕ), s.work = [] ∧
      Internal.finish s = d.1 ∧
      Relation.RelatesInSteps (Internal.Step g roots) (Internal.initial roots) s n ∧
      d.2 = 4 + 2 * roots.length + 4 * n +
        2 * (d.1.preorder.length + d.1.postorder.length + d.1.parents.length) := by
  obtain ⟨s, hs, hd, ht⟩ := dfs_exact_steps g roots
  refine ⟨?_, s, _, hs, hd, ht, rfl⟩
  have bound {xs : List V} (hx : xs.Nodup) : xs.length ≤ g.vertices.length :=
    hx.length_le_of_subset (fun v _ => g.vertices_complete v)
  have ha := bound hr
  have hb := bound (preorder_nodup g roots)
  have hc := bound (postorder_nodup g roots)
  have hp := bound (parent_children_nodup g roots)
  rw [List.length_map] at hp
  have he : ((dfs g roots).preorder.map fun v => (g.adjacency v).length).sum ≤
      g.adjacencyEntryCount := by
    unfold DirectedAdjacency.adjacencyEntryCount
    rw [← List.sum_toFinset _ (preorder_nodup g roots), ← List.sum_toFinset _ g.vertices_nodup]
    exact Finset.sum_le_sum_of_subset fun v _ => List.mem_toFinset.mpr (g.vertices_complete v)
  simp only [passC, volume]
  omega

/-- Filter the roots by `seed`, run DFS and store its preorder as a set. Charge the two
list scans, including seed lookups and set insertions, in addition to the DFS pass. -/
def searchC (seed : V → Bool) : (V → Bool) × ℕ :=
  let d := passC g (g.vertices.filter seed)
  let seen := Std.HashSet.ofList d.1.preorder
  (seen.contains, d.2 + 4 + 4 * g.vertices.length + 3 * d.1.preorder.length)

/-- Searching a transpose finds exactly the vertices reaching some seed. The work bound
uses the transpose volume and assumes one lookup per seed test. -/
theorem search_spec (seed : V → Bool) :
    (∀ s, (searchC g.transpose seed).1 s = true ↔ ∃ t, seed t = true ∧ g.Reachable s t) ∧
    (searchC g.transpose seed).2 ≤ 24 * volume g.transpose := by
  constructor
  · intro s
    simp only [searchC, passC, Std.HashSet.contains_ofList, List.contains_iff_mem,
      mem_preorder_iff_reachable, List.mem_filter, g.transpose.vertices_complete, true_and,
      DirectedAdjacency.reachable_transpose_iff]
  · let roots := g.transpose.vertices.filter seed
    have hc := (pass_spec g.transpose roots (g.transpose.vertices_nodup.filter _)).1
    have hn := (preorder_nodup g.transpose roots).length_le_of_subset
      (fun v _ => g.transpose.vertices_complete v)
    change (passC g.transpose roots).2 + 4 + 4 * g.transpose.vertices.length +
      3 * (dfs g.transpose roots).preorder.length ≤ _
    unfold volume at hc ⊢
    omega

/-- Run two DFS passes, the second on the supplied reverse graph `r`. Charge finish-order
reversal, parent-set construction and root filtering, the counted split (including its
root set), and list construction and reversal in that split. -/
def blocksC (r : DirectedAdjacency V) : List (List V) × ℕ :=
  let first := passC g g.vertices
  let second := passC r first.1.postorder.reverse
  let roots := second.1.forestRoots
  let parts := splitPreorderC roots second.1.preorder
  (parts.1, first.2 + second.2 + parts.2 + 8 + 2 * first.1.postorder.length +
    4 * second.1.parents.length + 8 * second.1.preorder.length + 2 * roots.length)

/-- On a graph and its transpose the two passes yield the Kosaraju blocks, with work at
most 24 times the forward volume plus 36 times the reverse volume. -/
theorem blocks_spec :
    (blocksC g g.transpose).1 = kosarajuSCCs g ∧
    (blocksC g g.transpose).2 ≤ 24 * volume g + 36 * volume g.transpose := by
  let order := decreasingFinishAll g
  let d := dfs g.transpose order
  constructor
  · exact splitPreorderC_fst d.forestRoots d.preorder
  · have first := (pass_spec g g.vertices g.vertices_nodup).1
    have second := (pass_spec g.transpose order (decreasingFinishAll_nodup g)).1
    have split := splitPreorderC_cost_le d.forestRoots d.preorder
    have bound {xs : List V} (hx : xs.Nodup) : xs.length ≤ g.transpose.vertices.length :=
      hx.length_le_of_subset (fun v _ => g.transpose.vertices_complete v)
    have hr := bound (forestRoots_nodup g.transpose order)
    have hd := bound (preorder_nodup g.transpose order)
    have hp := bound (parent_children_nodup g.transpose order)
    rw [List.length_map] at hp
    have hf := (postorder_nodup g g.vertices).length_le_of_subset
      (fun v _ => g.vertices_complete v)
    change (passC g g.vertices).2 + (passC g.transpose order).2 +
      (splitPreorderC d.forestRoots d.preorder).2 + 8 + 2 * (dfs g g.vertices).postorder.length +
      4 * d.parents.length + 8 * d.preorder.length + 2 * d.forestRoots.length ≤ _
    dsimp only [d, volume] at split first second ⊢
    omega

end Cslib.CTL.Fair.Linear
