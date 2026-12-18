/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Graph.EdmondsKarp
public import MathlibExt.Combinatorics.Words.DeBruijnExtension
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Extending de Bruijn sequences with evenly spread new symbols

Becher and Cortés extend a de Bruijn sequence `v` of order `n` over `k` symbols to one over
`k + 1` symbols in which `v` is a subsequence and the new symbol occurs in every `n + 2k - 1`
consecutive symbols. They cut the `k ^ n` edges of `v`, its words of length `n` read circularly,
into `k ^ (n - 1)` blocks of `k` consecutive edges, choose one head word in each block, each word
once, with the Edmonds–Karp maximum-flow algorithm on a unit-capacity assignment network, and
splice at each chosen head a closed walk of the de Bruijn graph through the words with the new
symbol.

This file states and proves that construction:

* the network (`Node`, `Arc`, `arcEnds`, `networkArcs`, `arcCapacity`) and the operation count of
  the head selection (`searchWork`, `pathWork`, `runWork`, `choiceWork`);
* `exists_extension_with_spread_symbols`: the Edmonds–Karp flow on the network is feasible, has
  value `k ^ (n - 1)` and chooses distinct heads, one in each block; splicing closed walks at those
  heads gives the extension (`SplicesAtHeads`); and selecting the heads takes `O(k ^ (3n - 2))`
  operations in the count of `choiceWork`.

The value `k ^ (n - 1)` of the flow comes from a perfect matching of the blocks with the head
words (`MetaMathlibExt.DeBruijnExtension.IsDeBruijn.exists_bijective_heads`, Hall's theorem) and
the maximality of the Edmonds–Karp flow (`EdmondsKarp.edmondsKarp_maximal`); the spliced
sequence is `MetaMathlibExt.DeBruijnExtension.IsDeBruijn.exists_option_extension_of_heads`.

## References

* V. Becher and L. Cortés, "Extending de Bruijn sequences to larger alphabets", *Information
  Processing Letters* 168 (2021), 106085; arXiv:1907.00056v2, Sections 1–2, Theorem 1 and
  Propositions 1–2.
-/

@[expose] public section

namespace WantedExt.Biology.DeBruijnExtensionWanted

open Cslib.Algorithms.Lean
open EdmondsKarp

/-- The symbol of the list `v` read circularly at position `i`: `some` of the entry at position
`i` modulo the length of `v`, and `none` when `v` is empty. -/
def circularSymbol {α : Type*} (v : List α) (i : ℕ) : Option α :=
  v[(i % v.length)]?

/-- `v` is a circular subsequence of `w`: some rotation of `v` is obtained from some rotation of
`w` by deleting symbols. -/
def CircularSubsequence {α : Type*} (v w : List α) : Prop :=
  ∃ r s : ℕ, (v.rotate r).Sublist (w.rotate s)

/-- Every circular window of `w` of length `length`, one starting at each position of `w`,
contains the symbol `a`. -/
def EveryWindowContains {α : Type*} (a : α) (length : ℕ) (w : List α) : Prop :=
  ∀ start : Fin w.length, ∃ j : Fin length,
    circularSymbol w (start.val + j.val) = some a

/-- After each occurrence of `a` in `w`, read circularly, the next occurrence of `a`, possibly
after crossing the end of the list, comes after at most `bound` other symbols. -/
def GapsAtMost {α : Type*} (a : α) (bound : ℕ) (w : List α) : Prop :=
  ∀ start : Fin w.length, circularSymbol w start.val = some a →
    ∃ distance : ℕ, 0 < distance ∧ distance ≤ bound + 1 ∧
      circularSymbol w (start.val + distance) = some a ∧
      ∀ j : ℕ, 0 < j → j < distance → circularSymbol w (start.val + j) ≠ some a

@[nolint docBlame]
abbrev Word (n k : ℕ) := Fin (n - 1) → Fin k

@[nolint docBlame]
abbrev Block (n k : ℕ) := Fin (k ^ (n - 1))

/-- The vertices of the assignment network: a source, one vertex for each word of length
`n - 1` over `Fin k`, one for each of the `k ^ (n - 1)` blocks, and a sink, as disjoint
summands. -/
abbrev Node (n k : ℕ) := Unit ⊕ (Word n k ⊕ (Block n k ⊕ Unit))

/-- The arcs of the assignment network: one for each word of length `n - 1` (from the source),
one for each of the `k` edge positions of each of the `k ^ (n - 1)` blocks (from the head word of
that edge to the block), and one for each block (to the sink). -/
abbrev Arc (n k : ℕ) := Word n k ⊕ ((Block n k × Fin k) ⊕ Block n k)

/-- The word of length `n - 1` formed by the symbols of `v` at positions `i + 1, …, i + n - 1`,
read circularly: the head of the edge (the `n` symbols) starting at position `i`. The default
symbol `0` is used only when `v` is empty, which a de Bruijn sequence over a nonempty alphabet
is not. -/
def headWord (n k : ℕ) (hk : 0 < k) (v : List (Fin k)) (i : ℕ) : Word n k :=
  fun j => (circularSymbol v (i + 1 + j.val)).getD ⟨0, hk⟩

@[nolint docBlame]
def edgeTail {α : Type*} (n : ℕ) (edge : Fin n → α) : Fin (n - 1) → α :=
  fun j => edge ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le n 1)⟩

@[nolint docBlame]
def edgeHead {α : Type*} (n : ℕ) (edge : Fin n → α) : Fin (n - 1) → α :=
  fun j => edge ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩

/-- A nonempty closed walk at the word `base` of length `n - 1` over the enlarged alphabet: a list
of words of length `n`, each containing the new symbol `none`, in which the first starts with
`base`, the last ends with `base`, and each ends with the first `n - 1` symbols of the next. -/
def ClosedDetour (n k : ℕ) (base : Fin (n - 1) → Option (Fin k))
    (edges : List (Fin n → Option (Fin k))) : Prop :=
  edges ≠ [] ∧
    edges.IsChain (fun e f => edgeHead n e = edgeTail n f) ∧
    edges.head?.map (edgeTail n) = some base ∧
    edges.getLast?.map (edgeHead n) = some base ∧
    ∀ edge ∈ edges, ∃ j : Fin n, edge j = none

/-- Each `detours b` is a closed detour at the word `choice b`, and the circular sequence of edges
of `w` (its words of length `n`, read circularly) is, up to rotation, the sequence of edges of `v`
with `detours b` inserted right after the edge at position `b * k + pick b`, for each block `b`. -/
def SplicesAtHeads (n k : ℕ) (v : List (Fin k)) (choice : Block n k → Word n k)
    (pick : Block n k → Fin k) (detours : Block n k → List (Fin n → Option (Fin k)))
    (w : List (Option (Fin k))) : Prop :=
  (∀ block, ClosedDetour n k (fun j => some (choice block j)) (detours block)) ∧
    List.IsRotated
      ((List.range w.length).map fun i =>
        fun j : Fin n => (circularSymbol w (i + j.val)).getD none)
      ((List.range v.length).flatMap fun i =>
        [fun j : Fin n => circularSymbol v (i + j.val)] ++
          (List.ofFn fun block : Block n k =>
            if i = block.val * k + (pick block).val then detours block else []).flatten)

@[nolint docBlame]
def arcEnds (n k : ℕ) (hk : 0 < k) (v : List (Fin k)) :
    Arc n k → Node n k × Node n k
  | .inl word => (.inl (), .inr (.inl word))
  | .inr (.inl (block, edge)) =>
      (.inr (.inl (headWord n k hk v (block.val * k + edge.val))),
        .inr (.inr (.inl block)))
  | .inr (.inr block) => (.inr (.inr (.inl block)), .inr (.inr (.inr ())))

@[nolint docBlame]
noncomputable def nodeIndex (n k : ℕ) : Node n k ≃ Fin (Fintype.card (Node n k)) :=
  Fintype.equivFin (Node n k)

/-- The arcs of the assignment network of `v`, as pairs of vertex numbers, one entry per arc: an
arc from the source to each word of length `n - 1`; for each block `b < k ^ (n - 1)` and each
`e < k`, an arc from the head word of the edge of `v` at position `b * k + e` to the block `b`; and
an arc from each block to the sink. Parallel arcs, which occur when two edges of a block have the
same head word, are kept as separate entries. -/
noncomputable def networkArcs (n k : ℕ) (hk : 0 < k) (v : List (Fin k)) :
    List (Fin (Fintype.card (Node n k)) × Fin (Fintype.card (Node n k))) := by
  classical
  exact (Finset.univ : Finset (Arc n k)).toList.map fun arc =>
    let ends := arcEnds n k hk v arc
    (nodeIndex n k ends.1, nodeIndex n k ends.2)

/-- The capacity from `u` to `v` given by a list of arcs: the number of entries of the list equal
to `(u, v)`, so that each arc has capacity one and parallel arcs add up, as the matrix
representation of capacities requires. -/
def arcCapacity {N : ℕ} (arcs : List (Fin N × Fin N)) (u v : Fin N) : ℕ :=
  (arcs.filter fun edge => edge == (u, v)).length

/-- Mathematical work for a materialized residual matrix and its transpose, followed by BFS from
the sink in the transposed residual graph, as the shortest-path search of Edmonds–Karp does:
one unit per matrix position, processed vertex, and inspected adjacency entry. Matrix reads,
residual tests, and queue operations are atomic; persistent-closure evaluation is excluded. -/
def searchWork {N : ℕ} (capacity : Fin N → Fin N → ℕ)
    (flow : Flow N) (sink : Fin N) : ℕ :=
  let graph := (residualGraph capacity flow).transpose
  let visited := (BreadthFirstSearch.bfs graph sink).order
  2 * ((List.finRange N).product (List.finRange N)).length + visited.length +
    (visited.map fun vertex => (graph.adjacency vertex).length).sum

/-- The operation count of reconstructing and applying an augmenting path: `N` for the row
inspected at each vertex of the path except the last (dense distance-descent reconstruction), and
`3` for each edge of the path (a bottleneck comparison and two directed matrix updates). -/
def pathWork {N : ℕ} (path : List (Fin N)) : ℕ :=
  ((path.dropLast).flatMap fun _ => List.finRange N).length + 3 * (pathEdges path).length

/-- The operation count of `EdmondsKarp.run` with the given fuel, from the given flow: it follows
the same searches, bottlenecks and augmentations, and adds `searchWork` for every round that runs a
search and `pathWork` for every augmenting path found. It counts the matrix operations of the
mathematical algorithm, not the evaluation of the implementation's flow closures. -/
def runWork {N : ℕ} (capacity : Fin N → Fin N → ℕ) (source sink : Fin N) :
    ℕ → Flow N → ℕ
  | 0, _ => 0
  | fuel + 1, flow =>
      if source = sink then 0
      else
        let work := searchWork capacity flow sink
        match shortestPath (residualGraph capacity flow) source sink with
        | none => work
        | some path => work + pathWork path + runWork capacity source sink fuel
            (augment flow path (pathBottleneck capacity flow path))

/-- The operation count of the head selection: `N ^ 2` for initializing the capacity matrix, one
per arc for accumulating the unit arcs and one per arc for scanning them to extract the assignment,
plus `runWork` for Edmonds–Karp with fuel one more than the source capacity, from the zero flow.
Word and block labels are atomic, as in the mathematical-operation model. -/
def choiceWork {N : ℕ} (arcs : List (Fin N × Fin N)) (source sink : Fin N) : ℕ :=
  let capacity := arcCapacity arcs
  ((List.finRange N).product (List.finRange N)).length + 2 * arcs.length +
    runWork capacity source sink (sourceCapacity capacity source + 1) (zeroFlow N)

open MetaMathlibExt.DeBruijnExtension

/-! ### Counting the network -/

private theorem card_node (n k : ℕ) : Fintype.card (Node n k) = 2 * k ^ (n - 1) + 2 := by
  simp only [Node, Word, Block, Fintype.card_sum, Fintype.card_unit, Fintype.card_fun,
    Fintype.card_fin]
  ring

private theorem length_networkArcs (n k : ℕ) (hk : 0 < k) (v : List (Fin k)) :
    (networkArcs n k hk v).length = (k + 2) * k ^ (n - 1) := by
  classical
  simp only [networkArcs, List.length_map, Finset.length_toList, Finset.card_univ, Arc, Word,
    Block, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  ring

-- The capacity between two vertices counts the arcs between them.
private theorem arcCapacity_networkArcs (n k : ℕ) (hk : 0 < k) (v : List (Fin k))
    (x y : Node n k) :
    arcCapacity (networkArcs n k hk v) (nodeIndex n k x) (nodeIndex n k y) =
      (Finset.univ.filter fun a => arcEnds n k hk v a = (x, y)).card := by
  classical
  unfold arcCapacity networkArcs
  rw [← List.countP_eq_length_filter, List.countP_map]
  have hp : ((fun edge => edge == ((nodeIndex n k) x, (nodeIndex n k) y)) ∘ fun arc =>
      ((nodeIndex n k) (arcEnds n k hk v arc).1, (nodeIndex n k) (arcEnds n k hk v arc).2)) =
      fun a => decide (arcEnds n k hk v a = (x, y)) := by
    funext a
    simp only [Function.comp_apply]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, Prod.mk.injEq]
    simp only [EmbeddingLike.apply_eq_iff_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact Prod.ext h1 h2
    · rintro h
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  rw [hp, ← Multiset.coe_countP, Finset.coe_toList, Multiset.countP_eq_card_filter, Finset.card,
    Finset.filter_val]

/-! ### The operation count -/

private theorem length_product' {α β : Type*} (l₁ : List α) (l₂ : List β) :
    (List.product l₁ l₂).length = l₁.length * l₂.length := by
  simp [List.product, List.length_flatMap, List.map_const', List.sum_replicate]

private theorem searchWork_le {N : ℕ} (capacity : Fin N → Fin N → ℕ) (flow : Flow N)
    (sink : Fin N) : searchWork capacity flow sink ≤ 3 * N ^ 2 + N := by
  unfold searchWork
  simp only [length_product', List.length_finRange]
  set graph := (residualGraph capacity flow).transpose
  have h1 : (BreadthFirstSearch.bfs graph sink).order.length ≤ N := by
    simpa using (BreadthFirstSearch.order_nodup graph sink).length_le_card
  have hadj : ∀ vertex, (graph.adjacency vertex).length ≤ N := by
    intro vertex
    simp only [graph, DirectedAdjacency.transpose, residualGraph]
    exact (List.length_filter_le _ _).trans (by simp)
  have h2 : ((BreadthFirstSearch.bfs graph sink).order.map fun vertex =>
      (graph.adjacency vertex).length).sum ≤ N * N := by
    calc _ ≤ ((BreadthFirstSearch.bfs graph sink).order.map fun _ => N).sum :=
          List.sum_le_sum fun vertex _ => hadj vertex
      _ = (BreadthFirstSearch.bfs graph sink).order.length * N := by simp
      _ ≤ N * N := Nat.mul_le_mul_right _ h1
  nlinarith

private theorem pathWork_le {N : ℕ} {path : List (Fin N)} (h : path.length ≤ N) :
    pathWork path ≤ N ^ 2 + 3 * N := by
  unfold pathWork
  rw [length_pathEdges, List.length_flatMap]
  simp only [List.length_finRange, List.map_const', List.sum_replicate, smul_eq_mul,
    List.length_dropLast]
  have : path.length - 1 ≤ N := by omega
  nlinarith

private theorem runWork_le {N : ℕ} (capacity : Fin N → Fin N → ℕ) (source sink : Fin N) :
    ∀ fuel flow, runWork capacity source sink fuel flow ≤ fuel * (4 * N ^ 2 + 4 * N) := by
  intro fuel
  induction fuel with
  | zero => intro _; simp [runWork]
  | succ fuel ih =>
    intro flow
    unfold runWork
    split_ifs
    · exact Nat.zero_le _
    · have hs := searchWork_le capacity flow sink
      split
      · nlinarith
      · rename_i path hpath
        have hp := pathWork_le (length_le_of_shortestPath hpath)
        have := ih (augment flow path (pathBottleneck capacity flow path))
        nlinarith

/-! ### The capacities of the assignment network -/

-- The number of arcs from `x` to `y`.
private noncomputable def cap (n k : ℕ) (hk : 0 < k) (v : List (Fin k)) (x y : Node n k) : ℕ :=
  (Finset.univ.filter fun a => arcEnds n k hk v a = (x, y)).card

private theorem sum_node {n k : ℕ} {M : Type*} [AddCommMonoid M] (G : Node n k → M) :
    ∑ y, G y = G (.inl ()) + ((∑ w, G (.inr (.inl w))) +
      ((∑ b, G (.inr (.inr (.inl b)))) + G (.inr (.inr (.inr ()))))) := by
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]

private theorem cap_eq (n k : ℕ) (hk : 0 < k) (v : List (Fin k)) (x y : Node n k) :
    cap n k hk v x y = match x, y with
      | .inl (), .inr (.inl _) => 1
      | .inr (.inl w), .inr (.inr (.inl b)) =>
          (Finset.univ.filter fun e : Fin k => headWord n k hk v (b.val * k + e.val) = w).card
      | .inr (.inr (.inl _)), .inr (.inr (.inr ())) => 1
      | _, _ => 0 := by
  classical
  unfold cap
  rw [Finset.card_filter]
  simp only [Arc, Fintype.sum_sum_type, Fintype.sum_prod_type, arcEnds, Prod.mk.injEq]
  rcases x with ⟨⟩ | w | b | ⟨⟩ <;> rcases y with ⟨⟩ | w' | b' | ⟨⟩
  all_goals try (simp; done)
  simp only [reduceCtorEq, Sum.inr.injEq, and_self, ↓reduceIte, Finset.sum_const_zero,
    Sum.inl.injEq, Finset.sum_boole, Nat.cast_id, add_zero, zero_add]
  rw [Finset.sum_eq_single b']
  · simp
  · intro x _ hx
    simp [hx]
  · simp

-- A feasible flow of value `k ^ (n - 1)` sends one unit into every block, each from one word, and
-- each word feeds at most one block.
private theorem flow_assignment {n k : ℕ} (hk : 0 < k) (v : List (Fin k))
    (F : Node n k → Node n k → ℤ) (skew : ∀ x y, F x y = -F y x)
    (bound : ∀ x y, F x y ≤ cap n k hk v x y)
    (cons_word : ∀ w, ∑ y, F (.inr (.inl w)) y = 0)
    (cons_block : ∀ b, ∑ y, F (.inr (.inr (.inl b))) y = 0)
    (value : ∑ y, F (.inl ()) y = (k ^ (n - 1) : ℕ)) :
    (∀ b : Block n k, ∃ w : Word n k, F (.inr (.inl w)) (.inr (.inr (.inl b))) = 1) ∧
    ∀ w (b b' : Block n k), F (.inr (.inl w)) (.inr (.inr (.inl b))) = 1 →
      F (.inr (.inl w)) (.inr (.inr (.inl b'))) = 1 → b = b' := by
  classical
  have hzero : ∀ x y, cap n k hk v x y = 0 → cap n k hk v y x = 0 → F x y = 0 := by
    intro x y h1 h2
    have := bound x y
    have := bound y x
    have := skew x y
    rw [h1] at *
    rw [h2] at *
    push_cast at *
    omega
  have hcap := cap_eq n k hk v
  have hnn : ∀ w b, 0 ≤ F (.inr (.inl w)) (.inr (.inr (.inl b))) := by
    intro w b
    have := bound (.inr (.inr (.inl b))) (.inr (.inl w))
    rw [hcap] at this
    have := skew (.inr (.inl w)) (.inr (.inr (.inl b)))
    push_cast at *
    omega
  have hsw : ∀ w, F (.inl ()) (.inr (.inl w)) ≤ 1 := by
    intro w
    have := bound (.inl ()) (.inr (.inl w))
    rw [hcap] at this
    exact_mod_cast this
  have hbt : ∀ b, F (.inr (.inr (.inl b))) (.inr (.inr (.inr ()))) ≤ 1 := by
    intro b
    have := bound (.inr (.inr (.inl b))) (.inr (.inr (.inr ())))
    rw [hcap] at this
    exact_mod_cast this
  -- the flow out of each word into the blocks is the flow into it from the source
  have hword : ∀ w, ∑ b, F (.inr (.inl w)) (.inr (.inr (.inl b))) =
      F (.inl ()) (.inr (.inl w)) := by
    intro w
    have h := cons_word w
    rw [sum_node] at h
    have h1 : ∀ w', F (.inr (.inl w)) (.inr (.inl w')) = 0 := fun w' =>
      hzero _ _ (by rw [hcap]) (by rw [hcap])
    have h2 : F (.inr (.inl w)) (.inr (.inr (.inr ()))) = 0 :=
      hzero _ _ (by rw [hcap]) (by rw [hcap])
    simp only [h1, h2, Finset.sum_const_zero, zero_add] at h
    rw [skew (.inr (.inl w)) (.inl ())] at h
    linarith
  -- the flow into each block from the words is the flow out of it into the sink
  have hblock : ∀ b, ∑ w, F (.inr (.inl w)) (.inr (.inr (.inl b))) =
      F (.inr (.inr (.inl b))) (.inr (.inr (.inr ()))) := by
    intro b
    have h := cons_block b
    rw [sum_node] at h
    have h1 : ∀ b', F (.inr (.inr (.inl b))) (.inr (.inr (.inl b'))) = 0 := fun b' =>
      hzero _ _ (by rw [hcap]) (by rw [hcap])
    have h2 : F (.inr (.inr (.inl b))) (.inl ()) = 0 := hzero _ _ (by rw [hcap]) (by rw [hcap])
    simp only [h1, h2, Finset.sum_const_zero, zero_add] at h
    have h3 : ∑ w, F (.inr (.inr (.inl b))) (.inr (.inl w)) =
        -∑ w, F (.inr (.inl w)) (.inr (.inr (.inl b))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun w _ => skew _ _
    linarith
  -- the source sends one unit to each word
  have hsrc : ∑ w, F (.inl ()) (.inr (.inl w)) = (k ^ (n - 1) : ℕ) := by
    have h := value
    rw [sum_node] at h
    have h1 : ∀ b, F (.inl ()) (.inr (.inr (.inl b))) = 0 := fun b =>
      hzero _ _ (by rw [hcap]) (by rw [hcap])
    have h2 : F (.inl ()) (.inr (.inr (.inr ()))) = 0 := hzero _ _ (by rw [hcap]) (by rw [hcap])
    have h3 : F (.inl ()) (.inl ()) = 0 := by
      have := skew (.inl ()) (.inl ())
      omega
    simp only [h1, h2, h3, Finset.sum_const_zero, zero_add, add_zero] at h
    exact h
  -- so every block sends one unit to the sink
  have hsink : ∀ b, F (.inr (.inr (.inl b))) (.inr (.inr (.inr ()))) = 1 := by
    have htot : ∑ b, F (.inr (.inr (.inl b))) (.inr (.inr (.inr ()))) = (k ^ (n - 1) : ℕ) := by
      simp_rw [← hblock]
      rw [Finset.sum_comm]
      simp_rw [hword]
      exact hsrc
    intro b
    by_contra hb
    have hlt : ∑ b, F (.inr (.inr (.inl b))) (.inr (.inr (.inr ()))) < ∑ _b : Block n k, (1 : ℤ) :=
      Finset.sum_lt_sum (fun b _ => hbt b) ⟨b, Finset.mem_univ _, lt_of_le_of_ne (hbt b) hb⟩
    simp only [Finset.sum_const, Finset.card_univ, Block, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hlt
    rw [htot] at hlt
    exact lt_irrefl _ hlt
  refine ⟨fun b => ?_, fun w b b' hb hb' => ?_⟩
  · have hsum := (hblock b).trans (hsink b)
    by_contra hnone
    push Not at hnone
    have hle : ∀ w, F (.inr (.inl w)) (.inr (.inr (.inl b))) ≤ 0 := by
      intro w
      have h1 := hnone w
      have h2 : F (.inr (.inl w)) (.inr (.inr (.inl b))) ≤ 1 := by
        rw [← hsum]
        exact Finset.single_le_sum (fun w _ => hnn w b) (Finset.mem_univ w)
      omega
    have : ∑ w, F (.inr (.inl w)) (.inr (.inr (.inl b))) ≤ 0 :=
      Finset.sum_nonpos fun w _ => hle w
    omega
  · by_contra hne
    have h2 : F (.inr (.inl w)) (.inr (.inr (.inl b))) + F (.inr (.inl w)) (.inr (.inr (.inl b'))) ≤
        ∑ b'', F (.inr (.inl w)) (.inr (.inr (.inl b''))) := by
      rw [← Finset.sum_pair (f := fun b'' => F (.inr (.inl w)) (.inr (.inr (.inl b'')))) hne]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun b'' _ _ => hnn w b''
    rw [hword w, hb, hb'] at h2
    have := hsw w
    omega

/-! ### A flow of value `k ^ (n - 1)` from a perfect matching -/

-- The flow of a matching `σ` of the blocks to the words, on the vertices of the network.
private def matchingFlow {n k : ℕ} (σ : Block n k → Word n k) : Node n k → Node n k → ℤ
  | .inl (), .inr (.inl _) => 1
  | .inr (.inl _), .inl () => -1
  | .inr (.inl w), .inr (.inr (.inl b)) => if σ b = w then 1 else 0
  | .inr (.inr (.inl b)), .inr (.inl w) => if σ b = w then -1 else 0
  | .inr (.inr (.inl _)), .inr (.inr (.inr ())) => 1
  | .inr (.inr (.inr ())), .inr (.inr (.inl _)) => -1
  | _, _ => 0

private theorem flowValue_nodeIndex {n k : ℕ} (flow : Flow (Fintype.card (Node n k)))
    (x : Node n k) :
    flowValue (nodeIndex n k x) flow = ∑ y, flow (nodeIndex n k x) (nodeIndex n k y) := by
  unfold flowValue
  exact (Equiv.sum_comp (nodeIndex n k) _).symm

-- The flow of a perfect matching that uses only arcs of the network is feasible and has value
-- `k ^ (n - 1)`.
private theorem matchingFlow_feasible {n k : ℕ} (hk : 0 < k) (v : List (Fin k))
    (σ : Block n k → Word n k) (hσ : Function.Bijective σ)
    (harc : ∀ b, ∃ e : Fin k, headWord n k hk v (b.val * k + e.val) = σ b) :
    let flow : Flow (Fintype.card (Node n k)) := fun i j =>
      matchingFlow σ ((nodeIndex n k).symm i) ((nodeIndex n k).symm j)
    IsFeasible (arcCapacity (networkArcs n k hk v)) (nodeIndex n k (.inl ()))
        (nodeIndex n k (.inr (.inr (.inr ())))) flow ∧
      flowValue (nodeIndex n k (.inl ())) flow = (k ^ (n - 1) : ℕ) := by
  classical
  intro flow
  have hflow : ∀ x y, flow (nodeIndex n k x) (nodeIndex n k y) = matchingFlow σ x y := by
    intro x y
    simp [flow]
  have hσe : ∀ w, ∑ b, (if σ b = w then (1 : ℤ) else 0) = 1 := by
    intro w
    obtain ⟨b, rfl⟩ := hσ.2 w
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'
      have : σ b' ≠ σ b := fun h => hb' (hσ.1 h)
      simp [this]
    · simp
  refine ⟨⟨fun i j => ?_, fun i j => ?_, fun i hi1 hi2 => ?_⟩, ?_⟩
  · obtain ⟨x, rfl⟩ := (nodeIndex n k).surjective i
    obtain ⟨y, rfl⟩ := (nodeIndex n k).surjective j
    rw [hflow, hflow]
    rcases x with ⟨⟩ | w | b | ⟨⟩ <;> rcases y with ⟨⟩ | w' | b' | ⟨⟩ <;>
      simp only [matchingFlow] <;> (try split_ifs) <;> simp
  · obtain ⟨x, rfl⟩ := (nodeIndex n k).surjective i
    obtain ⟨y, rfl⟩ := (nodeIndex n k).surjective j
    rw [hflow, arcCapacity_networkArcs]
    change matchingFlow σ x y ≤ (cap n k hk v x y : ℤ)
    rw [cap_eq]
    rcases x with ⟨⟩ | w | b | ⟨⟩ <;> rcases y with ⟨⟩ | w' | b' | ⟨⟩ <;>
      simp only [matchingFlow] <;> try split_ifs
    all_goals first
      | (simp; done)
      | (rename_i h
         obtain ⟨e, he⟩ := harc b'
         have : 0 < (Finset.univ.filter fun e : Fin k =>
             headWord n k hk v (b'.val * k + e.val) = w).card :=
           Finset.card_pos.2 ⟨e, by simp [he, h]⟩
         omega)
  · obtain ⟨x, rfl⟩ := (nodeIndex n k).surjective i
    rw [flowValue_nodeIndex]
    simp only [hflow]
    rw [sum_node]
    rcases x with ⟨⟩ | w | b | ⟨⟩
    · exact absurd rfl hi1
    · simp only [matchingFlow, Finset.sum_const_zero, hσe]
      simp
    · simp only [matchingFlow]
      have : ∑ w, (if σ b = w then (-1 : ℤ) else 0) = -1 := by
        rw [Finset.sum_ite_eq]
        simp
      simp [this]
    · exact absurd rfl hi2
  · rw [flowValue_nodeIndex]
    simp only [hflow]
    rw [sum_node]
    simp [matchingFlow, Word]

/-! ### Circular words as lists and as functions -/

private theorem cyclicWindow_eq_map' {α : Type*} {v : List α} (hv : v ≠ []) (i m : ℕ) :
    cyclicWindow v i m = (List.range m).map fun j =>
      v[(i + j) % v.length]'(Nat.mod_lt _ (List.length_pos_iff.2 hv)) := by
  unfold cyclicWindow
  rw [List.filterMap_eq_map_iff_forall_eq_some.2]
  intro j _
  exact List.getElem?_eq_getElem _

private theorem getElem?_cyclicWindow {α : Type*} {v : List α} (hv : v ≠ []) {i m j : ℕ}
    (hj : j < m) : (cyclicWindow v i m)[j]? = circularSymbol v (i + j) := by
  rw [cyclicWindow_eq_map' hv, List.getElem?_map, List.getElem?_range hj]
  simp [circularSymbol, List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_iff.2 hv))]

private theorem circularSymbol_mod_add {α : Type*} (w : List α) (x j : ℕ) :
    circularSymbol w (x % w.length + j) = circularSymbol w (x + j) := by
  unfold circularSymbol
  rw [Nat.mod_add_mod]

-- A list of symbols over the enlarged alphabet as a word of length `n`, `none` past its end.
private def toEdge {k : ℕ} (n : ℕ) (x : List (Option (Fin k))) : Fin n → Option (Fin k) :=
  fun j => x.getD j none

private theorem toEdge_cyclicWindow {k n : ℕ} {w : List (Option (Fin k))} (hw : w ≠ []) (i : ℕ) :
    toEdge n (cyclicWindow w i n) = fun j : Fin n => (circularSymbol w (i + j.val)).getD none := by
  funext j
  simp only [toEdge, List.getD_eq_getElem?_getD]
  rw [getElem?_cyclicWindow hw j.2]

private theorem toEdge_cyclicWindow_map {k n : ℕ} {v : List (Fin k)} (hv : v ≠ []) (i : ℕ) :
    toEdge n (cyclicWindow (v.map some) i n) = fun j : Fin n => circularSymbol v (i + j.val) := by
  funext j
  simp only [toEdge, List.getD_eq_getElem?_getD]
  rw [getElem?_cyclicWindow (by simpa using hv) j.2]
  simp only [circularSymbol, List.length_map, List.getElem?_map]
  cases v[(i + j.val) % v.length]? <;> rfl

/-! ### The spread of the new symbol -/

private theorem everyWindowContains_of_mem {α : Type*} {a : α} {L : ℕ} {w : List α}
    (h : ∀ i, a ∈ cyclicWindow w i L) : EveryWindowContains a L w := by
  intro start
  have := h start.val
  unfold cyclicWindow at this
  obtain ⟨j, hj, hja⟩ := List.mem_filterMap.1 this
  exact ⟨⟨j, List.mem_range.1 hj⟩, hja⟩

private theorem gapsAtMost_of_everyWindowContains {α : Type*} {a : α} {L : ℕ} {w : List α}
    (hL : 1 ≤ L) (h : EveryWindowContains a L w) : GapsAtMost a (L - 1) w := by
  classical
  intro start _
  have hpos : 0 < w.length := Nat.lt_of_le_of_lt (Nat.zero_le _) start.2
  obtain ⟨j, hj⟩ := h ⟨(start.val + 1) % w.length, Nat.mod_lt _ hpos⟩
  rw [circularSymbol_mod_add] at hj
  have hex : ∃ d, 0 < d ∧ circularSymbol w (start.val + d) = some a :=
    ⟨j.val + 1, by omega, by
      rw [show start.val + (j.val + 1) = start.val + 1 + j.val by omega]; exact hj⟩
  have hmin : Nat.find hex ≤ j.val + 1 := Nat.find_min' hex ⟨by omega, by
    rw [show start.val + (j.val + 1) = start.val + 1 + j.val by omega]; exact hj⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, (Nat.find_spec hex).2,
    fun i hi1 hi2 hc => Nat.find_min hex hi2 ⟨hi1, hc⟩⟩
  have := j.2
  omega

/-! ### Closed walks of words -/

private theorem closedDetour_map {n k : ℕ} (base : Fin (n - 1) → Option (Fin k))
    (D : List (List (Option (Fin k)))) (hne : D ≠ [])
    (hmem : ∀ x ∈ D, x.length = n ∧ none ∈ x)
    (hchain : D.IsChain fun x y => x.tail = y.dropLast)
    (hhead : D.head?.map (List.take (n - 1)) = some (List.ofFn base))
    (hlast : D.getLast?.map List.tail = some (List.ofFn base)) :
    ClosedDetour n k base (D.map (toEdge n)) := by
  refine ⟨by simpa using hne, ?_, ?_, ?_, ?_⟩
  · rw [List.isChain_map]
    refine List.IsChain.imp_of_mem_imp ?_ hchain
    intro x y hx hy hxy
    funext j
    have hy' := (hmem y hy).1
    simp only [edgeHead, edgeTail, toEdge, List.getD_eq_getElem?_getD]
    have h1 : x[j.val + 1]? = x.tail[j.val]? := by rw [List.getElem?_tail]
    have h2 : y[j.val]? = y.dropLast[j.val]? := by
      rw [List.getElem?_dropLast]
      have := j.2
      simp [show j.val < y.length - 1 by omega]
    rw [h1, h2, hxy]
  · rw [List.head?_map, Option.map_map]
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (fun h => hne (List.head?_eq_none_iff.1 h))
    rw [hx] at hhead ⊢
    simp only [Option.map_some, Option.some.injEq] at hhead ⊢
    funext j
    simp only [Function.comp_apply, edgeTail, toEdge, List.getD_eq_getElem?_getD]
    have : x[j.val]? = (x.take (n - 1))[j.val]? := by simp [j.2]
    rw [this, hhead, List.getElem?_ofFn]
    simp [j.2]
  · rw [List.getLast?_map, Option.map_map]
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (fun h => hne (List.getLast?_eq_none_iff.1 h))
    rw [hx] at hlast ⊢
    simp only [Option.map_some, Option.some.injEq] at hlast ⊢
    funext j
    simp only [Function.comp_apply, edgeHead, toEdge, List.getD_eq_getElem?_getD]
    have : x[j.val + 1]? = x.tail[j.val]? := by rw [List.getElem?_tail]
    rw [this, hlast, List.getElem?_ofFn]
    simp [j.2]
  · intro edge hedge
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hedge
    obtain ⟨hlen, hnone⟩ := hmem x hx
    obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hnone
    refine ⟨⟨j, by omega⟩, ?_⟩
    simp only [toEdge, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, hjx]
    rfl

private theorem some_getD_circularSymbol {α : Type*} {v : List α} (hv : v ≠ []) (x : ℕ) (d : α) :
    some ((circularSymbol v x).getD d) = circularSymbol v x := by
  unfold circularSymbol
  rw [List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_iff.2 hv))]
  rfl

-- The arithmetic of the operation count.
private theorem work_arith (k K R : ℕ) (hk : 1 ≤ k) (hK : 1 ≤ K)
    (hR : R ≤ (K + 1) * (4 * (2 * K + 2) ^ 2 + 4 * (2 * K + 2))) :
    (2 * K + 2) * (2 * K + 2) + 2 * ((k + 2) * K) + R ≤ 200 * (k * K ^ 3) := by
  have hK2 : K ^ 2 ≤ K ^ 3 := Nat.pow_le_pow_right hK (by norm_num)
  have hK1 : K ≤ K ^ 3 := by nlinarith
  have hkK : k * K ≤ k * K ^ 3 := Nat.mul_le_mul_left _ hK1
  have hK3 : K ^ 3 ≤ k * K ^ 3 := Nat.le_mul_of_pos_left _ hk
  nlinarith

-- The head word of an edge, read off a cyclic window.
private theorem headWord_eq_getElem? {m k : ℕ} (hk : 0 < k) {v : List (Fin k)} (hv : v ≠ [])
    (i : ℕ) (j : Fin (m + 1 - 1)) :
    some (headWord (m + 1) k hk v i j) = (cyclicWindow v (i + 1) m)[j.val]? := by
  rw [getElem?_cyclicWindow hv (by have := j.2; omega)]
  exact some_getD_circularSymbol hv _ _

-- The statement names its hypothesis `hn`, which the proof uses, as the wanted statement did.
set_option linter.unusedVariables false in
/-- Every de Bruijn sequence of positive order over a positive-sized alphabet extends to one
of the same order over exactly one additional symbol, preserving the original as a circular
subsequence. Every `n + 2*k - 1` symbols contain the new symbol; equivalently, successive new
symbols leave at most `n + 2*k - 2` other symbols between them.

The construction selects distinct head words from the `k^(n-1)` blocks of `k` Eulerian edges
using the specified unit-arc network, counting parallel occurrences separately, and inserts
closed walks of new-symbol edges at those selected heads to form the extended Eulerian cycle.
Edmonds–Karp saturates this assignment network. Selecting the heads has a uniform
`O(k^(3*n-2))` bound in the materialized-matrix mathematical-operation model of `choiceWork`;
this does not assert a runtime bound for the prerequisite's persistent-closure implementation.

Source: V. Becher and L. Cortés, "Extending de Bruijn sequences to larger alphabets",
Information Processing Letters 168 (2021), 106085, https://doi.org/10.1016/j.ipl.2020.106085;
arXiv:1907.00056v2 (2020), Sections 1–2, Theorem 1 and Propositions 1–2,
https://arxiv.org/abs/1907.00056v2. -/
public theorem exists_extension_with_spread_symbols :
    ∃ C : ℕ, 0 < C ∧
      ∀ (n k : ℕ) (hn : 1 ≤ n) (hk : 0 < k) (v : List (Fin k)),
        MetaMathlibExt.DeBruijnExtension.IsDeBruijn n v →
        let arcs := networkArcs n k hk v
        let capacity := arcCapacity arcs
        let source := nodeIndex n k (.inl ())
        let sink := nodeIndex n k (.inr (.inr (.inr ())))
        let flow := edmondsKarp capacity source sink
        ∃ (choice : Block n k → Word n k) (pick : Block n k → Fin k)
          (detours : Block n k → List (Fin n → Option (Fin k))) (w : List (Option (Fin k))),
          Fintype.card (Option (Fin k)) = k + 1 ∧
          MetaMathlibExt.DeBruijnExtension.IsDeBruijn n w ∧
          CircularSubsequence (v.map some) w ∧
          EveryWindowContains none (n + 2 * k - 1) w ∧
          GapsAtMost none (n + 2 * k - 2) w ∧
          SplicesAtHeads n k v choice pick detours w ∧
          Function.Injective choice ∧
          (∀ block : Block n k,
            choice block = headWord n k hk v (block.val * k + (pick block).val) ∧
              flow (nodeIndex n k (.inr (.inl (choice block))))
                (nodeIndex n k (.inr (.inr (.inl block)))) = 1) ∧
          IsFeasible capacity source sink flow ∧
          flowValue source flow = (k ^ (n - 1) : ℕ) ∧
          Fintype.card (Node n k) = 2 * k ^ (n - 1) + 2 ∧
          arcs.length = (k + 2) * k ^ (n - 1) ∧
          choiceWork arcs source sink ≤ C * k ^ (3 * n - 2)
 := by
  classical
  refine ⟨200, by norm_num, ?_⟩
  intro n k hn hk v hv
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  intro arcs capacity source sink flow
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hvne : v ≠ [] := by
    rw [← List.length_pos_iff, hv.1]
    exact Nat.pow_pos Fintype.card_pos
  have hKeq : k ^ (m + 1 - 1) = Fintype.card (Fin k) ^ m := by simp
  let ι : Block (m + 1) k ≃ Fin (Fintype.card (Fin k) ^ m) := finCongr hKeq
  have hι : ∀ b, ((ι b : Fin _) : ℕ) = b.val := fun b => rfl
  have hcapN : ∀ x y, capacity (nodeIndex _ _ x) (nodeIndex _ _ y) = cap (m + 1) k hk v x y :=
    fun x y => arcCapacity_networkArcs _ _ hk v x y
  have hst : source ≠ sink := by
    intro h
    have := (nodeIndex (m + 1) k).injective h
    simp at this
  have hfeas : IsFeasible capacity source sink flow := edmondsKarp_feasible capacity source sink
  -- the capacity leaving the source
  have hsrcCap : sourceCapacity capacity source = k ^ (m + 1 - 1) := by
    unfold sourceCapacity
    rw [← Equiv.sum_comp (nodeIndex (m + 1) k)]
    simp only [source, hcapN]
    rw [sum_node]
    simp only [cap_eq, Finset.sum_const, Finset.card_univ, Word, Fintype.card_fun,
      Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  -- a perfect matching gives a flow of value `k ^ (n - 1)`
  obtain ⟨g₀, p₀, hg₀, hp₀⟩ := hv.exists_bijective_heads (m := m)
  let σ : Block (m + 1) k → Word (m + 1) k := fun b j => (g₀ (ι b)).toList.getD j ⟨0, hk⟩
  have hσ : Function.Bijective σ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun b b' h => ?_, by simp [Block, Word]⟩
    apply ι.injective
    apply hg₀.1
    apply List.Vector.toList_injective
    apply List.ext_getElem (by simp)
    intro j h1 h2
    have := congrFun h ⟨j, by simpa using h1⟩
    simpa [σ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2] using this
  have harc : ∀ b, ∃ e : Fin k, headWord (m + 1) k hk v (b.val * k + e.val) = σ b := by
    intro b
    obtain ⟨h1, h2, h3⟩ := hp₀ (ι b)
    generalize hP : p₀ (ι b) = P at h1 h2 h3
    rw [hι, Fintype.card_fin] at h1 h2
    refine ⟨⟨P - b.val * k, by omega⟩, ?_⟩
    funext j
    apply Option.some_injective
    rw [headWord_eq_getElem? hk hvne, show b.val * k + (P - b.val * k) = P by omega, h3]
    simp only [σ]
    have hj : j.val < (g₀ (ι b)).toList.length := by
      rw [List.Vector.toList_length]
      have := j.2
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rfl
  obtain ⟨hcand, hcandv⟩ := matchingFlow_feasible hk v σ hσ harc
  have hval : flowValue source flow = (k ^ (m + 1 - 1) : ℕ) := by
    apply le_antisymm
    · have := flowValue_le_sourceCapacity hfeas
      rwa [hsrcCap] at this
    · rw [← hcandv]
      exact edmondsKarp_maximal capacity hst _ hcand
  -- the Edmonds–Karp flow chooses one head in each block, each word once
  let F : Node (m + 1) k → Node (m + 1) k → ℤ := fun x y =>
    flow (nodeIndex _ _ x) (nodeIndex _ _ y)
  have hcons : ∀ x, x ≠ .inl () → x ≠ .inr (.inr (.inr ())) → ∑ y, F x y = 0 := by
    intro x h1 h2
    rw [← flowValue_nodeIndex]
    exact hfeas.2.2 _ (fun h => h1 ((nodeIndex _ _).injective h))
      (fun h => h2 ((nodeIndex _ _).injective h))
  obtain ⟨hex, hinj⟩ := flow_assignment hk v F (fun x y => hfeas.1 _ _)
    (fun x y => by rw [← hcapN]; exact hfeas.2.1 _ _)
    (fun w => hcons _ (by simp) (by simp)) (fun b => hcons _ (by simp) (by simp))
    (by rw [← flowValue_nodeIndex]; exact hval)
  choose choice hchoice using hex
  have hpickex : ∀ b, ∃ e : Fin k, headWord (m + 1) k hk v (b.val * k + e.val) = choice b := by
    intro b
    have hc : cap (m + 1) k hk v (.inr (.inl (choice b))) (.inr (.inr (.inl b))) =
        (Finset.univ.filter fun e : Fin k =>
          headWord (m + 1) k hk v (b.val * k + e.val) = choice b).card := by
      rw [cap_eq]
    have h := hfeas.2.1 (nodeIndex _ _ (.inr (.inl (choice b))))
      (nodeIndex _ _ (.inr (.inr (.inl b))))
    have h1 : flow (nodeIndex _ _ (.inr (.inl (choice b))))
        (nodeIndex _ _ (.inr (.inr (.inl b)))) = 1 := hchoice b
    rw [hcapN, hc, h1] at h
    have hpos : 0 < (Finset.univ.filter fun e : Fin k =>
        headWord (m + 1) k hk v (b.val * k + e.val) = choice b).card := by
      have := Nat.one_le_cast.1 h
      omega
    obtain ⟨e, he⟩ := Finset.card_pos.1 hpos
    exact ⟨e, (Finset.mem_filter.1 he).2⟩
  choose pick hpick using hpickex
  have hchoice_inj : Function.Injective choice := by
    intro b b' h
    exact hinj (choice b) b b' (hchoice b) (by rw [h]; exact hchoice b')
  -- the extension with the petals at the chosen heads
  let g : Fin (Fintype.card (Fin k) ^ m) → List.Vector (Fin k) m := fun j =>
    ⟨List.ofFn (choice (ι.symm j)), by simp⟩
  have hg : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun j j' h => ?_, by simp⟩
    have h' := congrArg List.Vector.toList h
    simp only [g, List.Vector.toList_mk] at h'
    exact ι.symm.injective (hchoice_inj (List.ofFn_injective h'))
  let p : Fin (Fintype.card (Fin k) ^ m) → ℕ := fun j =>
    (ι.symm j).val * k + (pick (ι.symm j)).val
  have hp : ∀ j : Fin (Fintype.card (Fin k) ^ m),
      (j : ℕ) * Fintype.card (Fin k) ≤ p j ∧
        p j < (j : ℕ) * Fintype.card (Fin k) + Fintype.card (Fin k) := by
    intro j
    have hj : (j : ℕ) = (ι.symm j).val := by simp [ι]
    have := (pick (ι.symm j)).2
    simp only [Fintype.card_fin, p]
    rw [hj]
    omega
  have hpg : ∀ j, cyclicWindow v (p j + 1) m = (g j).toList := by
    intro j
    apply List.ext_getElem?
    intro i
    by_cases hi : i < m
    · have hi' : i < m + 1 - 1 := by omega
      simp only [g, List.Vector.toList_mk, List.getElem?_ofFn, hi', dite_true]
      rw [← hpick (ι.symm j)]
      exact (headWord_eq_getElem? hk hvne _ ⟨i, hi'⟩).symm
    · rw [List.getElem?_eq_none (by rw [length_cyclicWindow hvne]; omega),
        List.getElem?_eq_none (by simp; omega)]
  obtain ⟨w, D, hdb, hsub, hspread, hD, hedges⟩ := hv.exists_option_extension_of_heads g hg p hp hpg
  have hwne : w ≠ [] := by
    rw [← List.length_pos_iff, hdb.1]
    exact Nat.pow_pos Fintype.card_pos
  have hevery : EveryWindowContains none (m + 1 + 2 * k - 1) w := by
    apply everyWindowContains_of_mem
    intro i
    rw [show m + 1 + 2 * k - 1 = m + 2 * Fintype.card (Fin k) by rw [Fintype.card_fin]; omega]
    exact hspread i
  refine ⟨choice, pick, fun b => (D (ι b)).map (toEdge (m + 1)), w, by simp, hdb,
    ⟨0, 0, by simpa using hsub⟩, hevery, ?_, ⟨fun b => ?_, ?_⟩, hchoice_inj,
    fun b => ⟨(hpick b).symm, hchoice b⟩, hfeas, hval, card_node _ _,
    length_networkArcs _ _ hk v, ?_⟩
  · have := gapsAtMost_of_everyWindowContains (by omega) hevery
    rwa [show m + 1 + 2 * k - 1 - 1 = m + 1 + 2 * k - 2 by omega] at this
  · -- each petal is a closed walk at its chosen head
    obtain ⟨hne, hmem, hchain, hhead, hlast⟩ := hD (ι b)
    have hgb : (g (ι b)).toList.map some = List.ofFn fun j => some (choice b j) := by
      simp only [g, List.Vector.toList_mk, List.map_ofFn]
      rfl
    apply closedDetour_map _ _ hne hmem hchain
    · rw [hgb] at hhead
      simpa using hhead
    · rw [hgb] at hlast
      exact hlast
  · -- the edges, in their circular order
    have h := hedges.map (toEdge (m + 1))
    convert h using 1
    · rw [List.map_map]
      apply List.map_congr_left
      intro i _
      exact (toEdge_cyclicWindow hwne i).symm
    · rw [List.map_flatMap]
      apply List.flatMap_congr
      intro i _
      rw [List.map_cons, toEdge_cyclicWindow_map hvne, List.singleton_append, List.map_flatten,
        List.map_ofFn]
      congr 2
      rw [List.ofFn_congr hKeq]
      congr 1
      funext b
      have hb : ι (Fin.cast hKeq.symm b) = b := ι.apply_symm_apply b
      simp only [Function.comp_apply, hb, apply_ite (List.map (toEdge (m + 1))), List.map_nil]
      rfl
  · -- the operation count
    unfold choiceWork
    simp only [length_product', List.length_finRange]
    have hK : 1 ≤ k ^ m := Nat.one_le_pow _ _ hk
    have h1 := runWork_le (arcCapacity arcs) source sink
      (sourceCapacity (arcCapacity arcs) source + 1) (zeroFlow _)
    have hs : sourceCapacity (arcCapacity arcs) source = k ^ (m + 1 - 1) := hsrcCap
    have hB : (k ^ (m + 1 - 1) + 1) *
        (4 * Fintype.card (Node (m + 1) k) ^ 2 + 4 * Fintype.card (Node (m + 1) k)) =
        (k ^ m + 1) * (4 * (2 * k ^ m + 2) ^ 2 + 4 * (2 * k ^ m + 2)) := by
      rw [card_node, Nat.add_sub_cancel]
    have hNN : Fintype.card (Node (m + 1) k) * Fintype.card (Node (m + 1) k) =
        (2 * k ^ m + 2) * (2 * k ^ m + 2) := by
      rw [card_node, Nat.add_sub_cancel]
    have harcs : arcs.length = (k + 2) * k ^ m := length_networkArcs _ _ hk v
    have hpow : k ^ (3 * (m + 1) - 2) = k * (k ^ m) ^ 3 := by
      rw [show 3 * (m + 1) - 2 = 3 * m + 1 by omega]
      ring
    rw [hNN, harcs, hpow]
    exact work_arith k (k ^ m) _ hk hK (h1.trans (by rw [hs]; exact hB.le))

end WantedExt.Biology.DeBruijnExtensionWanted
