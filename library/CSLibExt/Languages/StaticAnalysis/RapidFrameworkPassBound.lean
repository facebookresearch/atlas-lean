/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.StaticAnalysis.RapidFramework
import Mathlib.Tactic.Common
import Mathlib.Data.Fin.VecNotation
import Std.Data.HashSet.Lemmas

/-!
# The Kam–Ullman pass bound for rapid dataflow frameworks

An admissible set of transfer functions is rapid if and only if Algorithm K, round-robin iteration
in reverse postorder, stops within `d + 3` passes on every flow graph of loop connectedness `d`
whose nodes carry transfer functions from the set. The upper bounds are in
`CSLibExt.Languages.StaticAnalysis.RapidFramework`; this file constructs flow graphs on which
Algorithm K is slow when rapidity fails, and states the theorem.

## The lower bounds

Suppose that `g ⊥ ⊓ p (h ⊥) ⊓ h ⊥ ≤ p (g ⊥)` fails, and let `d ≥ 1`. The ladder is the flow graph
with nodes `0, …, d + 4` and entry `0`. The nodes `1`, `2` and `3` carry `h`, `g` and `p`, and all
other nodes carry the identity. Its edges are

* `0 → 1 → 4` and `0 → 2 → d + 4`,
* `4 → 5 → ⋯ → d + 4` and `4 → 3 → d + 4`, and
* `d + 4 → d + 3 → ⋯ → 4`, the `d` back edges.

The value `h ⊥` enters at node `4` and reaches every later node in the first pass. The value `g ⊥`
enters at node `d + 4`, crosses one back edge per pass and arrives at node `4` in pass `d + 1`. In
that pass it goes on through node `3` and comes back to node `d + 4` as `p (g ⊥)`, which needs `d`
more passes to arrive at node `4`. Until then the value at node `4` is at least
`g ⊥ ⊓ p (h ⊥) ⊓ h ⊥`, so pass `2 d + 1` still changes it.

If already `g ⊥ ⊓ p (g ⊥) ≤ p (p (g ⊥))` fails, a node with a self-loop suffices: the entry carries
`g`, its only successor carries `p`, and the loop connectedness is `0`.

These flow graphs are constructed here and may differ from those of the source.

## Admissibility

The last clause of `IsAdmissibleFunctionSpace` serves only to pass from the elements `h ⊥` with
`h ∈ F` to all elements of the semilattice. For a distributive function space without that clause,
`forall_passCountK_le_iff` shows that Algorithm K stops within `d + 3` passes on every flow graph
if and only if the rapidity condition holds at the elements `h ⊥`. The condition may then still
fail at an element that lies below no `h ⊥`.

## Main results

* `exists_two_mul_add_two_le_passCountK`: the lower bound from the ladder.
* `exists_four_le_passCountK`: the lower bound from the self-loop.
* `forall_passCountK_le_iff`: the characterization for every distributive function space, with
  rapidity required only at the elements `h ⊥` with `h ∈ F`.
* `kam_ullman_rapid_pass_bound`: the theorem for admissible sets of transfer functions.

## References

* J. B. Kam and J. D. Ullman, "Global Data Flow Analysis and Iterative Algorithms", *Journal of
  the ACM* 23(1) (1976), 158–171, doi:10.1145/321921.321938 (not read; unverified).
* M. S. Hecht and J. D. Ullman, "A Simple Algorithm for Global Data Flow Analysis Problems", *SIAM
  Journal on Computing* 4(4) (1975), 519–532, doi:10.1137/0204044 (not read; unverified).
-/

@[expose] public section

namespace Cslib.StaticAnalysis

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.DepthFirstSearch Cslib.Algorithms.Lean.DepthFirstSearch.Internal

/-! ### Running a depth-first search by hand -/

section Run

variable {V : Type*} [DecidableEq V] [Hashable V] (adj : DirectedAdjacency V) (r : V)

/-- The depth-first search from `r` leads from every state with work list `W`, visited set `S` and
nodes `post` finished so far (latest first) to one with `W'`, `S'` and `post'`. -/
private def Run (W : List (Frame V)) (S : Set V) (post : List V) (W' : List (Frame V))
    (S' : Set V) (post' : List V) : Prop :=
  ∀ s : Machine V, s.work = W → (∀ v, v ∈ s.visited ↔ v ∈ S) → s.postorderRev = post →
    ∃ s', Steps adj [r] s s' ∧ s'.work = W' ∧ (∀ v, v ∈ s'.visited ↔ v ∈ S') ∧
      s'.postorderRev = post'

variable {adj r}

private theorem Run.trans {W₁ W₂ W₃ : List (Frame V)} {S₁ S₂ S₃ : Set V} {l₁ l₂ l₃ : List V}
    (h₁ : Run adj r W₁ S₁ l₁ W₂ S₂ l₂) (h₂ : Run adj r W₂ S₂ l₂ W₃ S₃ l₃) :
    Run adj r W₁ S₁ l₁ W₃ S₃ l₃ := by
  intro s hw hS hl
  obtain ⟨s₂, hs₂, hw₂, hS₂, hl₂⟩ := h₁ s hw hS hl
  obtain ⟨s₃, hs₃, h⟩ := h₂ s₂ hw₂ hS₂ hl₂
  exact ⟨s₃, Relation.ReflTransGen.trans hs₂ hs₃, h⟩

private theorem Run.skip {p : Option V} {v : V} {W : List (Frame V)} {S : Set V} {l : List V}
    (hv : v ∈ S) : Run adj r (Frame.enter p v :: W) S l W S l := by
  intro s hw hS hl
  exact ⟨_, .single (Step.skip s p v W hw ((hS v).2 hv)), rfl, hS, hl⟩

private theorem Run.exit {v : V} {W : List (Frame V)} {S : Set V} {l : List V} :
    Run adj r (Frame.exit v :: W) S l W S (v :: l) := by
  intro s hw hS hl
  exact ⟨_, .single (Step.exit s v W hw), rfl, hS, by rw [← hl]⟩

private theorem Run.discover {p : Option V} {v : V} {W : List (Frame V)} {S S' : Set V}
    {l ns : List V} (hv : v ∉ S) (hS' : ∀ u, u ∈ S' ↔ u = v ∨ u ∈ S)
    (hns : adj.adjacency v = ns) :
    Run adj r (Frame.enter p v :: W) S l
      (ns.map (Frame.enter (some v)) ++ Frame.exit v :: W) S' l := by
  intro s hw hS hl
  refine ⟨_, .single (Step.discover s p v W hw (fun h => hv ((hS v).1 h))), ?_, fun u => ?_, hl⟩
  · rw [← hns]
    rfl
  · rw [hS', ← hS u, Std.HashSet.mem_insert, beq_iff_eq, eq_comm]

private theorem Run.postorder_eq {S : Set V} {l : List V}
    (h : Run adj r [Frame.enter none r] ∅ [] [] S l) : (dfs adj [r]).postorder = l.reverse := by
  obtain ⟨s, hs, hw, -, hl⟩ := h (initial [r]) rfl
    (fun v => by simp [initial]) rfl
  have := IsLeftFirstDFS.eq_dfs (adj := adj) (roots := [r]) ⟨s, hs, hw, rfl⟩
  rw [← this, ← hl]
  rfl

end Run

/-- If reverse postorder is increasing in `ρ`, the back edges are the edges along which `ρ` does
not increase. -/
private theorem isBackEdge_iff_of_pairwise {V : Type*} [DecidableEq V] [Hashable V]
    {G : FlowGraph V} {ρ : V → ℕ} {l : List V} (hl : G.traversal.postorder = l.reverse)
    (h : l.Pairwise fun a b => ρ a < ρ b) {u v : V} (huv : G.Edge u v) :
    G.IsBackEdge u v ↔ ρ v ≤ ρ u := by
  have hmem : ∀ x, x ∈ G.traversal.postorder := fun x =>
    (mem_postorder_iff_reachable _ _ x).2 ⟨G.entry, by simp, G.reachable_entry x⟩
  have h' : G.traversal.postorder.Pairwise fun a b => ρ b < ρ a := by
    rw [hl]
    exact List.pairwise_reverse.2 h
  have hlt : ∀ a b, G.finishIndex a < G.finishIndex b → ρ b < ρ a := by
    intro a b hab
    have ha := List.idxOf_lt_length_of_mem (hmem a)
    have hb := List.idxOf_lt_length_of_mem (hmem b)
    simpa using List.pairwise_iff_getElem.1 h' _ _ ha hb hab
  rw [G.isBackEdge_iff_finishIndex_le huv]
  refine ⟨fun hle => ?_, fun hle => not_lt.1 fun hvu => (hlt v u hvu).not_ge hle⟩
  rcases hle.lt_or_eq with hlt' | heq
  · exact (hlt u v hlt').le
  · rw [(List.idxOf_inj (hmem u)).1 heq]

/-! ### The ladder -/

section Ladder

variable (d : ℕ)

/-- The node with number `k ≤ d + 4`. -/
private def nd (k : ℕ) : Fin (d + 5) := ⟨min k (d + 4), by omega⟩

/-- Out-neighbours in the ladder, by node number. -/
private def nextNodes : ℕ → List (Fin (d + 5))
  | 0 => [nd d 1, nd d 2]
  | 1 => [nd d 4]
  | 2 => [nd d (d + 4)]
  | 3 => [nd d (d + 4)]
  | k + 4 => (if k < d then [nd d (k + 5)] else []) ++ [if k = 0 then nd d 3 else nd d (k + 3)]

private def ladderAdjacency : DirectedAdjacency (Fin (d + 5)) where
  vertices := List.finRange (d + 5)
  vertices_nodup := List.nodup_finRange _
  vertices_complete := List.mem_finRange
  adjacency v := nextNodes d v.val

private theorem ladder_edge_iff (hd : 1 ≤ d) (u v : Fin (d + 5)) :
    (ladderAdjacency d).Edge u v ↔
      (u.val = 0 ∧ (v.val = 1 ∨ v.val = 2)) ∨ (u.val = 1 ∧ v.val = 4) ∨
      ((u.val = 2 ∨ u.val = 3) ∧ v.val = d + 4) ∨ (u.val = 4 ∧ v.val = 3) ∨
      (4 ≤ u.val ∧ u.val < d + 4 ∧ v.val = u.val + 1) ∨ (5 ≤ u.val ∧ v.val + 1 = u.val) := by
  have hu := u.isLt
  change v ∈ nextNodes d u.val ↔ _
  generalize u.val = k at hu
  match k with
  | 0 | 1 | 2 | 3 =>
    simp only [nextNodes, List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, nd, true_and,
      true_or, or_true, Nat.min_self]
    omega
  | k + 4 =>
    simp only [nextNodes, List.mem_append, List.mem_singleton]
    split <;> split <;>
      simp only [List.mem_singleton, List.not_mem_nil, false_or, Fin.ext_iff, nd] <;> omega

variable {d}

private theorem nd_val {k : ℕ} (hk : k ≤ d + 4) : (nd d k).val = k := Nat.min_eq_left hk

private theorem nd_edge (hd : 1 ≤ d) {j k : ℕ} (hj : j ≤ d + 4) (hk : k ≤ d + 4)
    (h : (j = 0 ∧ (k = 1 ∨ k = 2)) ∨ (j = 1 ∧ k = 4) ∨ ((j = 2 ∨ j = 3) ∧ k = d + 4) ∨
      (j = 4 ∧ k = 3) ∨ (4 ≤ j ∧ j < d + 4 ∧ k = j + 1) ∨ (5 ≤ j ∧ k + 1 = j)) :
    (ladderAdjacency d).Edge (nd d j) (nd d k) := by
  rw [ladder_edge_iff d hd, nd_val hj, nd_val hk]
  exact h

private theorem ladder_adjacency_nd {k : ℕ} (hk : k ≤ d + 4) :
    (ladderAdjacency d).adjacency (nd d k) = nextNodes d k := by
  change nextNodes d (nd d k).val = _
  rw [nd_val hk]

/-- The ladder with its entry `0`. -/
private def ladder (hd : 1 ≤ d) : FlowGraph (Fin (d + 5)) where
  toDirectedAdjacency := ladderAdjacency d
  entry := nd d 0
  reachable_entry := by
    have hstep : ∀ {j k : ℕ}, j ≤ d + 4 → k ≤ d + 4 → _ →
        (ladderAdjacency d).Reachable (nd d 0) (nd d j) →
        (ladderAdjacency d).Reachable (nd d 0) (nd d k) :=
      fun hj hk h hr => Relation.ReflTransGen.tail hr (nd_edge hd hj hk h)
    have h1 := hstep (j := 0) (k := 1) (by omega) (by omega) (by omega) .refl
    have h2 := hstep (j := 0) (k := 2) (by omega) (by omega) (by omega) .refl
    have h4 : ∀ i, i ≤ d → (ladderAdjacency d).Reachable (nd d 0) (nd d (i + 4)) := by
      intro i
      induction i with
      | zero => exact fun _ => hstep (by omega) (by omega) (by omega) h1
      | succ i ih => exact fun hi => hstep (by omega) (by omega) (by omega) (ih (by omega))
    have h3 := hstep (j := 4) (k := 3) (by omega) (by omega) (by omega) (h4 0 (by omega))
    intro v
    have hv : v = nd d v.val := Fin.ext (nd_val (by omega)).symm
    rw [hv]
    match hk : v.val with
    | 0 => exact .refl
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | k + 4 => exact h4 k (by omega)

/-- The search below the node `i ≥ 5` finishes the nodes `i, …, d + 4`, from the last to the
first. -/
private theorem run_rungs (m : ℕ) : ∀ (i : ℕ) (p : Option (Fin (d + 5)))
    (W : List (Frame (Fin (d + 5)))) (l : List (Fin (d + 5))), i + (m + 1) = d + 5 → 5 ≤ i →
    Run (ladderAdjacency d) (nd d 0) (Frame.enter p (nd d i) :: W)
      {v | v.val = 0 ∨ v.val = 1 ∨ (4 ≤ v.val ∧ v.val < i)} l W
      {v | v.val = 0 ∨ v.val = 1 ∨ 4 ≤ v.val} ((List.range' i (m + 1)).map (nd d) ++ l) := by
  induction m with
  | zero =>
    intro i p W l hi h5
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 4 := ⟨i - 4, by omega⟩
    refine (Run.discover (S' := {v | v.val = 0 ∨ v.val = 1 ∨ 4 ≤ v.val}) (ns := [nd d (k + 3)])
      ?_ ?_ ?_).trans ((Run.skip ?_).trans Run.exit)
    · simp only [Set.mem_ofPred_eq, nd]; omega
    · intro u; simp only [Set.mem_ofPred_eq, nd, Fin.ext_iff]; omega
    · rw [ladder_adjacency_nd (by omega), nextNodes, ite_eq_right (by omega),
        ite_eq_right (by omega)]; rfl
    · simp only [Set.mem_ofPred_eq, nd]; omega
  | succ m ih =>
    intro i p W l hi h5
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 4 := ⟨i - 4, by omega⟩
    refine (Run.discover (S' := {v | v.val = 0 ∨ v.val = 1 ∨ (4 ≤ v.val ∧ v.val < k + 5)})
      (ns := [nd d (k + 5), nd d (k + 3)]) ?_ ?_ ?_).trans
      ((ih (k + 5) _ _ l (by omega) (by omega)).trans ((Run.skip ?_).trans Run.exit))
    · simp only [Set.mem_ofPred_eq, nd]; omega
    · intro u; simp only [Set.mem_ofPred_eq, nd, Fin.ext_iff]; omega
    · rw [ladder_adjacency_nd (by omega), nextNodes, ite_eq_left (by omega),
        ite_eq_right (by omega)]; rfl
    · simp only [Set.mem_ofPred_eq, nd]; omega

private theorem ladder_postorder (hd : 1 ≤ d) : (ladder hd).traversal.postorder =
    ([nd d 0, nd d 2, nd d 1, nd d 4, nd d 3] ++ (List.range' 5 d).map (nd d)).reverse := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  refine Run.postorder_eq (adj := ladderAdjacency _) (r := nd _ 0) (S := Set.univ) ?_
  refine (Run.discover (S' := {v | v.val = 0}) (ns := [nd _ 1, nd _ 2]) ?_ ?_ ?_).trans
    ((Run.discover (S' := {v | v.val = 0 ∨ v.val = 1}) (ns := [nd _ 4]) ?_ ?_ ?_).trans
    ((Run.discover (S' := {v | v.val = 0 ∨ v.val = 1 ∨ (4 ≤ v.val ∧ v.val < 5)})
      (ns := [nd _ 5, nd _ 3]) ?_ ?_ ?_).trans
    ((run_rungs m 5 _ _ _ (by omega) le_rfl).trans
    ((Run.discover (S' := {v | v.val ≠ 2}) (ns := [nd _ (m + 5)]) ?_ ?_ ?_).trans
    ((Run.skip ?_).trans (Run.exit.trans (Run.exit.trans (Run.exit.trans
    ((Run.discover (S' := Set.univ) (ns := [nd _ (m + 5)]) ?_ ?_ ?_).trans
    ((Run.skip ?_).trans (Run.exit.trans ?_)))))))))))
  · simp
  · intro u
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, or_false, nd, Fin.ext_iff]
    omega
  · rw [ladder_adjacency_nd (by omega)]; rfl
  · simp only [Set.mem_ofPred_eq, nd]; omega
  · intro u; simp only [Set.mem_ofPred_eq, nd, Fin.ext_iff]; omega
  · rw [ladder_adjacency_nd (by omega)]; rfl
  · simp only [Set.mem_ofPred_eq, nd]; omega
  · intro u; simp only [Set.mem_ofPred_eq, nd, Fin.ext_iff]; omega
  · rw [ladder_adjacency_nd (by omega), nextNodes, ite_eq_left (by omega), ite_eq_left rfl]; rfl
  · simp only [Set.mem_ofPred_eq, nd]; omega
  · intro u; simp only [Set.mem_ofPred_eq, nd, Fin.ext_iff]; omega
  · rw [ladder_adjacency_nd (by omega)]; rfl
  · simp only [Set.mem_ofPred_eq, nd]; omega
  · simp only [Set.mem_ofPred_eq, nd]; omega
  · intro u; simp only [Set.mem_ofPred_eq, Set.mem_univ, nd, Fin.ext_iff, true_iff]; omega
  · rw [ladder_adjacency_nd (by omega)]; rfl
  · exact Set.mem_univ _
  · rw [List.append_nil]
    exact Run.exit (adj := ladderAdjacency _) (r := nd _ 0) (v := nd _ 0) (W := [])

/-- The position of a node of the ladder in reverse postorder. -/
private def rank : ℕ → ℕ
  | 1 => 2
  | 2 => 1
  | 3 => 4
  | 4 => 3
  | k => k

private theorem rank_of_five_le {k : ℕ} (hk : 5 ≤ k) : rank k = k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- The back edges of the ladder are its down edges. -/
private theorem ladder_isBackEdge_iff (hd : 1 ≤ d) (u v : Fin (d + 5)) :
    (ladder hd).IsBackEdge u v ↔ 5 ≤ u.val ∧ v.val + 1 = u.val := by
  have hsorted : ([nd d 0, nd d 2, nd d 1, nd d 4, nd d 3] ++
      (List.range' 5 d).map (nd d)).Pairwise fun a b => rank a.val < rank b.val := by
    have hval : ∀ k, k ≤ 4 → (nd d k).val = k := fun k hk => nd_val (by omega)
    have hrung : ∀ b ∈ (List.range' 5 d).map (nd d), 5 ≤ rank b.val := by
      intro b hb
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hb
      rw [List.mem_range'_1] at hk
      rw [nd_val (by omega), rank_of_five_le hk.1]
      exact hk.1
    refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
    · simp [hval, rank]
    · refine List.pairwise_map.2 ((List.pairwise_lt_range' (s := 5) (n := d)).imp_of_mem ?_)
      intro a b ha hb hab
      rw [List.mem_range'_1] at ha hb
      rwa [nd_val (by omega), nd_val (by omega), rank_of_five_le ha.1, rank_of_five_le hb.1]
    · intro a ha b hb
      refine lt_of_lt_of_le ?_ (hrung b hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp [hval, rank]
  have hback := isBackEdge_iff_of_pairwise (ladder_postorder hd) hsorted (u := u) (v := v)
  constructor
  · intro h
    have h1 := (ladder_edge_iff d hd u v).1 h.1
    have h2 := (hback h.1).1 h
    rcases h1 with ⟨hu, hv | hv⟩ | ⟨hu, hv⟩ | ⟨hu | hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hu', hv⟩ | h1
    · simp [hu, hv, rank] at h2
    · simp [hu, hv, rank] at h2
    · simp [hu, hv, rank] at h2
    · rw [hu, hv, rank_of_five_le (by omega)] at h2
      simp only [rank] at h2; omega
    · rw [hu, hv, rank_of_five_le (by omega)] at h2
      simp only [rank] at h2; omega
    · simp [hu, hv, rank] at h2
    · rw [hv, rank_of_five_le (by omega : 5 ≤ u.val + 1)] at h2
      rcases hu.lt_or_eq with hu | hu
      · rw [rank_of_five_le hu] at h2; omega
      · rw [← hu] at h2; simp only [rank] at h2; omega
    · exact h1
  · intro h
    have hedge : (ladder hd).Edge u v := (ladder_edge_iff d hd u v).2 (by omega)
    refine (hback hedge).2 ?_
    rw [rank_of_five_le h.1]
    rcases Nat.lt_or_ge v.val 5 with hv | hv
    · have : v.val = 4 := by omega
      rw [this]; simp only [rank]; omega
    · rw [rank_of_five_le hv]; omega

/-- The path down the ladder from the node `i + 4`, without this node. -/
private def descent : ℕ → List (Fin (d + 5))
  | 0 => []
  | i + 1 => nd d (i + 4) :: descent i

private theorem descent_spec (hd : 1 ≤ d) (i : ℕ) (hi : i ≤ d) :
    (nd d (i + 4) :: descent i).IsChain (ladder hd).Edge ∧
      (nd d (i + 4) :: descent i).Nodup ∧ (∀ v ∈ descent (d := d) i, v.val < i + 4) ∧
      (ladder hd).backEdgeCount (nd d (i + 4) :: descent i) = i := by
  induction i with
  | zero => simp [descent, FlowGraph.backEdgeCount]
  | succ i ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    have hback : (ladder hd).IsBackEdge (nd d (i + 1 + 4)) (nd d (i + 4)) := by
      rw [ladder_isBackEdge_iff, nd_val (by omega), nd_val (by omega)]
      omega
    have hlt : ∀ v ∈ descent (d := d) (i + 1), v.val < i + 1 + 4 := by
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · rw [nd_val (by omega)]; omega
      · exact (h3 v hv).trans (by omega)
    refine ⟨List.isChain_cons_cons.2 ⟨hback.1, h1⟩, List.nodup_cons.2 ⟨fun hmem => ?_, h2⟩, hlt, ?_⟩
    · have := hlt _ hmem
      rw [nd_val (by omega)] at this
      omega
    · rw [descent, (ladder hd).backEdgeCount_cons_cons_of_isBackEdge hback, h4]

/-- The ladder with `d` down edges has loop connectedness `d`. -/
private theorem ladder_loopConnectedness (hd : 1 ≤ d) : (ladder hd).loopConnectedness = d := by
  apply le_antisymm
  · refine ((ladder hd).loopConnectedness_le_card
      (T := (Finset.range d).image fun k => nd d (k + 4)) ?_).trans
      (Finset.card_image_le.trans (Finset.card_range d).le)
    intro u v h _
    rw [ladder_isBackEdge_iff] at h
    have := u.isLt
    refine Finset.mem_image.2 ⟨v.val - 4, Finset.mem_range.2 (by omega), Fin.ext ?_⟩
    rw [nd_val (by omega)]
    omega
  · obtain ⟨h1, h2, -, h4⟩ := descent_spec hd d le_rfl
    exact h4.symm.le.trans ((ladder hd).backEdgeCount_le_loopConnectedness h1 h2)

/-! ### Algorithm K on the ladder -/

variable {L : Type*} [SemilatticeInf L] [OrderBot L]

/-- The transfer functions on the ladder: `h` at node `1`, `g` at node `2`, `p` at node `3` and the
identity at every other node. -/
private def ladderTransfer (p g h : L → L) (v : Fin (d + 5)) : L → L :=
  if v.val = 1 then h else if v.val = 2 then g else if v.val = 3 then p else id

omit [OrderBot L] in
private theorem ladderTransfer_monotone {p g h : L → L} (hp : Monotone p) (hg : Monotone g)
    (hh : Monotone h) (v : Fin (d + 5)) : Monotone (ladderTransfer p g h v) := by
  unfold ladderTransfer
  split_ifs
  exacts [hh, hg, hp, monotone_id]

/-- After `2 d + 1` passes the value at node `4` is at most `p (g ⊥)`. -/
private theorem ladder_upper (hd : 1 ≤ d) {p g h : L → L} (hp : Monotone p) (hg : Monotone g)
    (hh : Monotone h) :
    (ladder hd).roundsK (ladderTransfer p g h) (2 * d + 1) (nd d 4) ≤ (p (g ⊥) : L) := by
  set A := (ladder hd).roundsK (ladderTransfer p g h) with hA
  -- A value at node `d + 4` reaches node `4` after `d` more passes.
  have hclimb : ∀ k i, i ≤ d → A (k + i) (nd d (d + 4 - i)) ≤ A k (nd d (d + 4)) := by
    intro k i
    induction i with
    | zero => exact fun _ => le_rfl
    | succ i ih =>
      intro hi
      refine le_trans ?_ (ih (by omega))
      have h1 := (ladder hd).roundsK_succ_le_of_edge (ladderTransfer_monotone hp hg hh)
        (nd_edge hd (j := d + 4 - i) (k := d + 4 - (i + 1)) (by omega) (by omega) (by omega))
        (k + i)
      have h2 : ladderTransfer p g h (nd d (d + 4 - i)) = id := by
        simp only [ladderTransfer, nd_val (show d + 4 - i ≤ d + 4 by omega)]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rwa [h2, WithTop.map_id] at h1
  -- Along the edges out of the nodes `0, …, 4` values are transferred within one pass.
  have hforward : ∀ k i j, i < 5 → (ladder hd).Edge (nd d i) (nd d j) →
      A (k + 1) (nd d j) ≤ WithTop.map (ladderTransfer p g h (nd d i)) (A (k + 1) (nd d i)) := by
    intro k i j h5 hij
    refine (ladder hd).roundsK_succ_le_of_not_isBackEdge _ hij (fun hb => ?_) k
    rw [ladder_isBackEdge_iff, nd_val (by omega)] at hb
    omega
  have htransfer : ∀ i, i ≤ 4 → ladderTransfer p g h (nd d i) =
      if i = 1 then h else if i = 2 then g else if i = 3 then p else id := by
    intro i hi
    rw [ladderTransfer, nd_val (by omega)]
  have h0 : A 1 (nd d 0) = (⊥ : L) := (ladder hd).rounds_entry _ 1
  have h2 := hforward 0 0 2 (by omega) (nd_edge hd (by omega) (by omega) (by omega))
  rw [htransfer 0 (by omega), h0] at h2
  have h3 := (hforward 0 2 (d + 4) (by omega) (nd_edge hd (by omega) le_rfl (by omega))).trans
    ((ladderTransfer_monotone hp hg hh _).withTop_map h2)
  rw [htransfer 2 (by omega)] at h3
  have h4 := (hclimb 1 d le_rfl).trans h3
  rw [Nat.add_comm 1 d, Nat.add_sub_cancel_left] at h4
  have h5 := hforward d 4 3 (by omega) (nd_edge hd (by omega) (by omega) (by omega))
  rw [htransfer 4 (by omega)] at h5
  have h6 := (hforward d 3 (d + 4) (by omega) (nd_edge hd (by omega) le_rfl (by omega))).trans
    ((ladderTransfer_monotone hp hg hh _).withTop_map (h5.trans (monotone_id.withTop_map h4)))
  rw [htransfer 3 (by omega)] at h6
  have h7 := (hclimb (d + 1) d le_rfl).trans h6
  rwa [Nat.add_sub_cancel_left, show d + 1 + d = 2 * d + 1 by omega] at h7

/-- The height of a node on the ladder, node `3` counting as node `4`. -/
private def height (j : ℕ) : ℕ := if j = 3 then 4 else j

/-- A lower bound for the value at a node of the ladder after `k` passes. A value entering node
`d + 4` needs one pass for each step from there to node `4`. -/
private def ladderBound (d : ℕ) (x y : L) (k j : ℕ) : L :=
  if j ≤ 2 then ⊥ else if k + height j ≤ d + 4 then x else
    if k + height j ≤ 2 * d + 4 then y else ⊥

/-- After `2 d` passes the value at node `4` is at least `g ⊥ ⊓ p (h ⊥) ⊓ h ⊥`. -/
private theorem ladder_lower (hd : 1 ≤ d) {p g h : L → L} (hp : Monotone p) (hg : Monotone g)
    (hh : Monotone h) :
    ((g ⊥ ⊓ p (h ⊥) ⊓ h ⊥ : L) : WithTop L) ≤
      (ladder hd).roundsK (ladderTransfer p g h) (2 * d) (nd d 4) := by
  set y := g ⊥ ⊓ p (h ⊥) ⊓ h ⊥ with hy
  have hyx : y ≤ h ⊥ := inf_le_right
  have hyg : y ≤ g ⊥ := inf_le_left.trans inf_le_left
  have hyp : y ≤ p (h ⊥) := inf_le_left.trans inf_le_right
  set B := ladderBound d (h ⊥) y with hB
  have hheight : ∀ j, j ≠ 3 → height j = j := fun j hj => ite_eq_right hj
  have hBlow : ∀ k j, j ≤ 2 → B k j = ⊥ := fun k j hj => ite_eq_left hj
  have hBx : ∀ k j, B k j ≤ h ⊥ := by
    intro k j
    simp only [hB, ladderBound]
    split_ifs
    exacts [bot_le, le_rfl, hyx, bot_le]
  have hBy : ∀ k j, d + 4 < k + height j → B k j ≤ y := by
    intro k j hj
    simp only [hB, ladderBound]
    rw [ite_eq_right (c := k + height j ≤ d + 4) (by omega)]
    split_ifs
    exacts [bot_le, le_rfl, bot_le]
  have hBmono : ∀ k k' j j', (j' ≤ 2 → j ≤ 2) → k' + height j' ≤ k + height j →
      B k j ≤ B k' j' := by
    intro k k' j j' hj hk
    simp only [hB, ladderBound]
    split_ifs <;> first | exact bot_le | exact le_rfl | exact hyx | omega
  suffices ∀ k, (fun v => (B k v.val : WithTop L)) ≤
      (ladder hd).roundsK (ladderTransfer p g h) k by
    refine le_trans (WithTop.coe_le_coe.2 ?_) (this (2 * d) (nd d 4))
    simp only [nd_val (show 4 ≤ d + 4 by omega), hB, ladderBound, height]
    split_ifs <;> first | omega | exact le_rfl
  intro k
  induction k with
  | zero =>
    intro v
    by_cases hv : v = nd d 0
    · subst hv
      change (B 0 (nd d 0).val : WithTop L) ≤ _
      rw [hBlow 0 _ (by rw [nd_val (by omega)]; omega)]
      exact bot_le
    · have : (ladder hd).roundsK (ladderTransfer p g h) 0 v = ⊤ := ite_eq_right hv
      rw [this]
      exact le_top
  | succ k ih =>
    refine (ladder hd).le_roundsK_succ (ladderTransfer_monotone hp hg hh)
      (le_trans (fun v => WithTop.coe_le_coe.2 (hBmono _ _ _ _ id (by omega))) ih) ?_ ?_
    · intro u v huv hb
      rw [ladder_isBackEdge_iff] at hb
      refine WithTop.coe_le_coe.2 ?_
      have hu := u.isLt
      simp only [ladderTransfer]
      rcases (ladder_edge_iff d hd u v).1 huv with
        ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu | hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hu', hv⟩ | h1
      · rw [hBlow _ v.val (by omega)]
        exact bot_le
      · rw [hu, ite_eq_left rfl, hBlow _ 1 (by omega)]
        exact hBx _ _
      · rw [hu, ite_eq_right (by omega), ite_eq_left rfl, hBlow _ 2 le_rfl, hv]
        exact (hBy _ _ (by rw [hheight _ (by omega)]; omega)).trans hyg
      · rw [hu, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, hv]
        by_cases hk : k + 1 ≤ d
        · have h1 : B (k + 1) 3 = h ⊥ := by
            simp only [hB, ladderBound]
            rw [show height 3 = 4 from rfl, ite_eq_right (by omega), ite_eq_left (by omega)]
          rw [h1]
          exact (hBy _ _ (by rw [hheight _ (by omega)]; omega)).trans hyp
        · have h1 : B (k + 1) (d + 4) = ⊥ := by
            simp only [hB, ladderBound]
            rw [hheight _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega)]
          rw [h1]
          exact bot_le
      · rw [hu, hv, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hBmono _ _ _ _ (by omega) (by simp [height])
      · rw [hv, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hBmono _ _ _ _ (by omega) (by
          rw [hheight _ (by omega), hheight _ (by omega)]; omega)
      · exact absurd h1 hb
    · intro u v hb
      rw [ladder_isBackEdge_iff] at hb
      have h1 : ladderTransfer p g h u = id := by
        simp only [ladderTransfer]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [h1, WithTop.map_id]
      refine le_trans (WithTop.coe_le_coe.2 (hBmono _ _ _ _ (by omega) ?_)) (ih u)
      rw [hheight _ (by omega), hheight _ (by omega)]
      omega

/-- If `g ⊥ ⊓ p (h ⊥) ⊓ h ⊥ ≤ p (g ⊥)` fails, Algorithm K makes at least `2 d + 2` passes on the
ladder. -/
private theorem ladder_le_passCountK (hd : 1 ≤ d) {p g h : L → L} (hp : Monotone p)
    (hg : Monotone g) (hh : Monotone h) (hfail : ¬ g ⊥ ⊓ p (h ⊥) ⊓ h ⊥ ≤ p (g ⊥)) :
    ((2 * d + 2 : ℕ) : ℕ∞) ≤ (ladder hd).passCountK (ladderTransfer p g h) := by
  refine (ladder hd).le_passCount_of_rounds_succ_ne fun heq => hfail (WithTop.coe_le_coe.1 ?_)
  exact (ladder_lower hd hp hg hh).trans
    ((congrFun heq (nd d 4)).symm.le.trans (ladder_upper hd hp hg hh))

end Ladder

/-! ### A self-loop -/

section SelfLoop

private def selfLoop : FlowGraph (Fin 2) where
  vertices := List.finRange 2
  vertices_nodup := List.nodup_finRange _
  vertices_complete := List.mem_finRange
  adjacency _ := [1]
  entry := 0
  reachable_entry v := by
    match v with
    | 0 => exact .refl
    | 1 => exact .single (List.mem_singleton.2 rfl)

private theorem selfLoop_edge_iff (u v : Fin 2) : selfLoop.Edge u v ↔ v = 1 := List.mem_singleton

private theorem selfLoop_isBackEdge_iff (u v : Fin 2) :
    selfLoop.IsBackEdge u v ↔ u = 1 ∧ v = 1 := by
  have hpost : selfLoop.traversal.postorder = [0, 1].reverse := by
    refine Run.postorder_eq (adj := selfLoop.toDirectedAdjacency) (r := 0) (S := Set.univ) ?_
    refine (Run.discover (S' := {0}) (ns := [1]) ?_ ?_ rfl).trans
      ((Run.discover (S' := Set.univ) (ns := [1]) ?_ ?_ rfl).trans
      ((Run.skip (Set.mem_univ _)).trans (Run.exit.trans Run.exit)))
    · simp
    · simp
    · simp
    · intro u
      match u with
      | 0 => simp
      | 1 => simp
  have hback := isBackEdge_iff_of_pairwise (ρ := Fin.val) hpost (by simp) (u := u) (v := v)
  constructor
  · intro h
    have hv := (selfLoop_edge_iff u v).1 h.1
    subst hv
    have := (hback h.1).1 h
    exact ⟨Fin.ext (by have := u.isLt; simp only [Fin.val_one] at this ⊢; omega), rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact (hback ((selfLoop_edge_iff 1 1).2 rfl)).2 le_rfl

private theorem selfLoop_loopConnectedness : selfLoop.loopConnectedness = 0 := by
  refine Nat.le_zero.1 ((selfLoop.loopConnectedness_le_card (T := ∅) ?_).trans_eq
    Finset.card_empty)
  intro u v h hne
  obtain ⟨rfl, rfl⟩ := (selfLoop_isBackEdge_iff u v).1 h
  exact absurd rfl hne

variable {L : Type*} [SemilatticeInf L] [OrderBot L]

private theorem selfLoop_le_passCountK {p g : L → L} (hp : Monotone p) (hg : Monotone g)
    (hfail : ¬ g ⊥ ⊓ p (g ⊥) ≤ p (p (g ⊥))) :
    ((4 : ℕ) : ℕ∞) ≤ selfLoop.passCountK ![g, p] := by
  have hmono : ∀ v : Fin 2, Monotone ((![g, p] : Fin 2 → L → L) v) := by
    intro v
    match v with
    | 0 => exact hg
    | 1 => exact hp
  have h01 : selfLoop.Edge 0 1 := (selfLoop_edge_iff 0 1).2 rfl
  have h11 : selfLoop.Edge 1 1 := (selfLoop_edge_iff 1 1).2 rfl
  have hnb : ¬ selfLoop.IsBackEdge 0 1 := by simp [selfLoop_isBackEdge_iff]
  set A := selfLoop.roundsK ![g, p] with hA
  have h0 : ∀ k, A k 0 = (⊥ : L) := fun k => selfLoop.rounds_entry _ k
  have hstep : ∀ k (c : L), (c : WithTop L) ≤ A k 1 → c ≤ g ⊥ → (c : WithTop L) ≤
      WithTop.map p (A k 1) → (c : WithTop L) ≤ A (k + 1) 1 := by
    intro k c h1 h2 h3
    refine selfLoop.le_roundsK_succ hmono (y := ![((⊥ : L) : WithTop L), (c : WithTop L)])
      ?_ ?_ ?_ 1
    · intro v
      match v with
      | 0 => exact (h0 k).symm.le
      | 1 => exact h1
    · intro u v huv hb
      rw [selfLoop_isBackEdge_iff] at hb
      obtain rfl := (selfLoop_edge_iff u v).1 huv
      match u with
      | 0 => exact WithTop.coe_le_coe.2 h2
      | 1 => exact absurd ⟨rfl, rfl⟩ hb
    · intro u v hb
      obtain ⟨rfl, rfl⟩ := (selfLoop_isBackEdge_iff u v).1 hb
      exact h3
  have hl1 : ((g ⊥ : L) : WithTop L) ≤ A 1 1 := hstep 0 _ le_top le_rfl le_top
  have hl2 : ((g ⊥ ⊓ p (g ⊥) : L) : WithTop L) ≤ A 2 1 :=
    hstep 1 _ ((WithTop.coe_le_coe.2 inf_le_left).trans hl1) inf_le_left
      ((WithTop.coe_le_coe.2 inf_le_right).trans (hp.withTop_map hl1))
  have hu1 : A 1 1 ≤ (g ⊥ : L) := by
    have h := selfLoop.roundsK_succ_le_of_not_isBackEdge ![g, p] h01 hnb 0
    rwa [← hA, h0] at h
  have hu2 := (selfLoop.roundsK_succ_le_of_edge hmono h11 1).trans (hp.withTop_map hu1)
  have hu3 := (selfLoop.roundsK_succ_le_of_edge hmono h11 2).trans (hp.withTop_map hu2)
  refine selfLoop.le_passCount_of_rounds_succ_ne (k := 2) fun heq =>
    hfail (WithTop.coe_le_coe.1 ?_)
  exact hl2.trans ((congrFun heq 1).symm.le.trans hu3)

end SelfLoop

/-! ### The theorem -/

universe u

variable {L : Type*} [SemilatticeInf L] [OrderBot L] {F : Set (L → L)}

/-- **Slow flow graphs without rapidity.** Let `F` be a distributive function space on a
meet-semilattice with a least element `⊥`, and suppose that `g ⊥ ⊓ p (h ⊥) ⊓ h ⊥ ≤ p (g ⊥)` fails
for some `p, g, h ∈ F`. For every `d ≥ 1` there is a flow graph of loop connectedness `d`, with
transfer functions from `F`, on which Algorithm K makes at least `2 d + 2` passes. The pass that
computes the first values and the last pass, which changes nothing, are counted. -/
theorem exists_two_mul_add_two_le_passCountK (hF : IsDistributiveFunctionSpace F)
    {p g h : L → L} (hp : p ∈ F) (hg : g ∈ F) (hh : h ∈ F)
    (hfail : ¬ g ⊥ ⊓ p (h ⊥) ⊓ h ⊥ ≤ p (g ⊥)) {d : ℕ} (hd : 1 ≤ d) :
    ∃ (n : ℕ) (G : FlowGraph (Fin n)) (f : Fin n → L → L), (∀ v, f v ∈ F) ∧
      G.loopConnectedness = d ∧ 2 * d + 2 ≤ G.passCountK f := by
  have hmono : ∀ f ∈ F, Monotone f := fun f hf => Monotone.of_map_inf (hF.map_inf f hf)
  refine ⟨d + 5, ladder hd, ladderTransfer p g h, fun v => ?_, ladder_loopConnectedness hd, ?_⟩
  · unfold ladderTransfer
    split_ifs
    exacts [hh, hg, hp, hF.id_mem]
  · exact_mod_cast ladder_le_passCountK hd (hmono p hp) (hmono g hg) (hmono h hh) hfail

/-- **A slow flow graph of loop connectedness zero.** Let `F` be a distributive function space on a
meet-semilattice with a least element `⊥`, and suppose that `g ⊥ ⊓ p (g ⊥) ≤ p (p (g ⊥))` fails for
some `p, g ∈ F`. There is a flow graph of loop connectedness `0`, with transfer functions from `F`,
on which Algorithm K makes at least four passes. The pass that computes the first values and the
last pass, which changes nothing, are counted. -/
theorem exists_four_le_passCountK (hF : IsDistributiveFunctionSpace F) {p g : L → L} (hp : p ∈ F)
    (hg : g ∈ F) (hfail : ¬ g ⊥ ⊓ p (g ⊥) ≤ p (p (g ⊥))) :
    ∃ (n : ℕ) (G : FlowGraph (Fin n)) (f : Fin n → L → L), (∀ v, f v ∈ F) ∧
      G.loopConnectedness = 0 ∧ 4 ≤ G.passCountK f := by
  refine ⟨2, selfLoop, ![g, p], fun v => ?_, selfLoop_loopConnectedness, ?_⟩
  · match v with
    | 0 => exact hg
    | 1 => exact hp
  · exact_mod_cast selfLoop_le_passCountK (Monotone.of_map_inf (hF.map_inf p hp))
      (Monotone.of_map_inf (hF.map_inf g hg)) hfail

/-- **The pass bound for a distributive function space.** Let `F` be a distributive function space
on a meet-semilattice with a least element `⊥`. Algorithm K stops within `d + 3` passes on every
flow graph with transfer functions from `F`, where `d` is the loop connectedness of the flow graph,
if and only if `g ⊥ ⊓ p (h ⊥) ⊓ h ⊥ ≤ p (g ⊥)` for all `p, g, h ∈ F`. The pass that computes the
first values and the last pass, which changes nothing, are counted. -/
theorem forall_passCountK_le_iff (hF : IsDistributiveFunctionSpace F) :
    (∀ (n : ℕ) (G : FlowGraph (Fin n)) (f : Fin n → L → L), (∀ v, f v ∈ F) →
      G.passCountK f ≤ G.loopConnectedness + 3) ↔
    ∀ p ∈ F, ∀ g ∈ F, ∀ h ∈ F, g ⊥ ⊓ p (h ⊥) ⊓ h ⊥ ≤ p (g ⊥) := by
  refine ⟨fun hK p hp g hg h hh => ?_, fun hrapid n G f hf => G.passCountK_le hF hrapid hf⟩
  by_contra hfail
  obtain ⟨n, G, f, hf, hd, hle⟩ :=
    exists_two_mul_add_two_le_passCountK hF hp hg hh hfail (d := 2) (by omega)
  have h5 := hle.trans (hK n G f hf)
  rw [hd] at h5
  have h6 : 2 * 2 + 2 ≤ 2 + 3 := mod_cast h5
  omega

/-- **Kam–Ullman pass bound for rapid dataflow frameworks.** Let `L` be a meet-semilattice with a
least element `⊥`, and let `F` be an admissible set of functions on `L`: its functions preserve
binary meets, it contains the identity and is closed under composition, and every element of `L`
lies below `f ⊥` for some `f ∈ F`. The set `F` is rapid when `g ⊥ ⊓ f x ⊓ x ≤ f (g ⊥)` for all
`f, g ∈ F` and all `x ∈ L`. All flow graphs below are finite, have all their nodes reachable from
the entry, and carry transfer functions from `F` at their nodes; the depth-first search that
follows their adjacency lists fixes the spanning tree, the reverse postorder and the loop
connectedness `d`, the largest number of back edges on a cycle-free path. Algorithm K and Algorithm
MK are round-robin iteration in reverse postorder from the value `⊥` at the entry, where the other
nodes start without a value (K) or at the greatest element (MK). The last pass, which changes
nothing, is counted, and for Algorithm K so is the pass that computes the first values.

1. `F` is rapid if and only if Algorithm K stops within `d + 3` passes on every flow graph.
2. If `F` is rapid, then on every flow graph Algorithm K stops within `d + 3` passes, and its values
   from then on are the meet-over-all-paths solution.
3. If `F` is not rapid, then for every `d ≥ 1` there is a flow graph of loop connectedness `d` on
   which Algorithm K makes at least `2 d + 2` passes, which is more than `d + 3` if `d ≥ 2`.
4. If `g ⊥ ⊓ f (g ⊥) ≤ f (f (g ⊥))` fails for some `f, g ∈ F`, there is a flow graph of loop
   connectedness `0` on which Algorithm K makes at least four passes.
5. If `L` has a greatest element `⊤`, then `F` is rapid if and only if `g ⊥ ⊓ f ⊤ ≤ f (g ⊥)` for all
   `f, g ∈ F`. If `F` is rapid, then on every flow graph Algorithm MK stops within `d + 2` passes,
   and its values from then on are the meet-over-all-paths solution.

No chain condition on `L` is assumed. The last condition on `F` is used only for 3 and for the `if`
direction of 1; `forall_passCountK_le_iff` is the characterization without it. The flow graphs for 3
and 4 are constructed here.

Source: J. B. Kam and J. D. Ullman, "Global Data Flow Analysis and Iterative Algorithms", *Journal
of the ACM* 23(1) (1976), 158–171, doi:10.1145/321921.321938, Theorems 1, 2 and 7
(not read; unverified).

Source: M. S. Hecht and J. D. Ullman, "A Simple Algorithm for Global Data Flow Analysis Problems",
*SIAM Journal on Computing* 4(4) (1975), 519–532, doi:10.1137/0204044, Theorem 2, for the bound
`d + 2` on bit-vector problems (not read; unverified). -/
theorem kam_ullman_rapid_pass_bound (hF : IsAdmissibleFunctionSpace F) :
    (IsRapid F ↔ ∀ (n : ℕ) (G : FlowGraph (Fin n)) (f : Fin n → L → L), (∀ v, f v ∈ F) →
      G.passCountK f ≤ G.loopConnectedness + 3) ∧
    (IsRapid F → ∀ (V : Type u) [DecidableEq V] [Hashable V] (G : FlowGraph V) (f : V → L → L),
      (∀ v, f v ∈ F) → G.passCountK f ≤ G.loopConnectedness + 3 ∧
        ∃ a : V → L, (∀ k : ℕ, G.passCountK f ≤ k → ∀ v, G.roundsK f k v = a v) ∧
          G.IsMeetOverAllPaths f a) ∧
    (¬ IsRapid F → ∀ d : ℕ, 1 ≤ d → ∃ (n : ℕ) (G : FlowGraph (Fin n)) (f : Fin n → L → L),
      (∀ v, f v ∈ F) ∧ G.loopConnectedness = d ∧ 2 * d + 2 ≤ G.passCountK f) ∧
    ((∃ f ∈ F, ∃ g ∈ F, ¬ g ⊥ ⊓ f (g ⊥) ≤ f (f (g ⊥))) →
      ∃ (n : ℕ) (G : FlowGraph (Fin n)) (f : Fin n → L → L),
        (∀ v, f v ∈ F) ∧ G.loopConnectedness = 0 ∧ 4 ≤ G.passCountK f) ∧
    ∀ [OrderTop L], (IsRapid F ↔ ∀ f ∈ F, ∀ g ∈ F, g ⊥ ⊓ f ⊤ ≤ f (g ⊥)) ∧
      (IsRapid F → ∀ (V : Type u) [DecidableEq V] [Hashable V] (G : FlowGraph V)
        (f : V → L → L), (∀ v, f v ∈ F) → G.passCountMK f ≤ G.loopConnectedness + 2 ∧
          ∃ a : V → L, (∀ k : ℕ, G.passCountMK f ≤ k → ∀ v, G.roundsMK f k v = a v) ∧
            G.IsMeetOverAllPaths f a) := by
  have hF' := hF.toIsDistributiveFunctionSpace
  refine ⟨hF.isRapid_iff_forall_mem.trans (forall_passCountK_le_iff hF').symm,
    fun h V _ _ G f hf => ?_, fun h d hd => ?_, ?_, fun {_} => ⟨isRapid_iff_of_orderTop hF.map_inf,
      fun h V _ _ G f hf => G.passCountMK_le hF' h hf⟩⟩
  · have hle := G.passCountK_le hF' (hF.isRapid_iff_forall_mem.1 h) hf
    exact ⟨hle, G.isMeetOverAllPaths_of_passCountK_lt_top (fun v => hF.map_inf _ (hf v))
      (hle.trans_lt (ENat.natCast_lt_top (G.loopConnectedness + 3)))⟩
  · rw [hF.isRapid_iff_forall_mem] at h
    push Not at h
    obtain ⟨p, hp, g, hg, k, hk, hfail⟩ := h
    exact exists_two_mul_add_two_le_passCountK hF' hp hg hk hfail hd
  · rintro ⟨p, hp, g, hg, hfail⟩
    exact exists_four_le_passCountK hF' hp hg hfail

end Cslib.StaticAnalysis
