/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Selection.MedianOfMedians
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.WithBot
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Lean.Elab.Tactic.Omega

/-!
# Bottleneck selection on indexed edge lists

Lower-median deletion and contraction preserve the threshold-reachability question.
A traversal of the original graph recovers a simple path at the least threshold.
-/

public section

namespace Cslib.Algorithms.Lean.BottleneckSearch

/-- An undirected edge with two integer vertex indices and an ordered key. -/
structure IndexedEdge (α : Type*) where
  left : Nat
  right : Nat
  key : α

/-- An edge-list search state with vertices numbered consecutively from zero. -/
structure SearchState (α : Type*) where
  vertexCount : Nat
  edges : List (IndexedEdge α)
  source : Nat
  target : Nat

@[expose] def addToAdjacency {α : Type*} (adj : Array (List Nat)) (e : IndexedEdge α) :
    Array (List Nat) :=
  (adj.modify e.left (e.right :: ·)).modify e.right (e.left :: ·)

@[expose] def adjacency {α : Type*} (n : Nat) (edges : List (IndexedEdge α)) : Array (List Nat) :=
  edges.foldl addToAdjacency (Array.replicate n [])

private theorem mem_modify_cons {adj : Array (List Nat)} {i u a v : Nat} (hu : u < adj.size) :
    v ∈ (adj.modify i (a :: ·)).getD u [] ↔ v ∈ adj.getD u [] ∨ i = u ∧ a = v := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h : i = u
  · subst i
    simp only [ite_true, Array.getElem?_eq_some_getElem adj u hu, Option.map_some,
      Option.getD_some, List.mem_cons, true_and]
    exact or_comm.trans (or_congr_right eq_comm)
  · simp [h]

@[expose] def incident {α : Type*} (e : IndexedEdge α) (u v : Nat) : Prop :=
  (e.left = u ∧ e.right = v) ∨ (e.right = u ∧ e.left = v)

private theorem mem_addToAdjacency {α : Type*} (adj : Array (List Nat)) (e : IndexedEdge α)
    {u v : Nat} (hu : u < adj.size) :
    v ∈ (addToAdjacency adj e).getD u [] ↔ v ∈ adj.getD u [] ∨ incident e u v := by
  unfold addToAdjacency
  rw [mem_modify_cons (by simpa using hu), mem_modify_cons hu, incident, or_assoc]

private theorem mem_foldl_adjacency {α : Type*} (edges : List (IndexedEdge α))
    (adj : Array (List Nat)) {u v : Nat} (hu : u < adj.size) :
    v ∈ (edges.foldl addToAdjacency adj).getD u [] ↔
      v ∈ adj.getD u [] ∨ ∃ e ∈ edges, incident e u v := by
  induction edges generalizing adj with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons, ih _ (by simpa [addToAdjacency] using hu), mem_addToAdjacency _ _ hu]
    simp only [List.mem_cons, or_assoc]
    constructor
    · intro h
      rcases h with ha | he | ⟨f, hf, hf'⟩
      · exact Or.inl ha
      · exact Or.inr ⟨e, Or.inl rfl, he⟩
      · exact Or.inr ⟨f, Or.inr hf, hf'⟩
    · rintro (ha | ⟨f, rfl | hf, he⟩)
      · exact Or.inl ha
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr ⟨f, hf, he⟩)

private theorem mem_adjacency_iff {α : Type*} (edges : List (IndexedEdge α)) {n u v : Nat}
    (hu : u < n) :
    v ∈ (adjacency n edges).getD u [] ↔ ∃ e ∈ edges, incident e u v := by
  unfold adjacency
  rw [mem_foldl_adjacency _ _ (by simpa using hu)]
  rw [Array.getD_eq_getD_getElem?, Array.getD_getElem?]
  simp [hu]

structure Forest where
  label : Array Nat
  parent : Array Nat
  count : Nat

@[expose] def discover (color u : Nat) (state : List Nat × Forest) (v : Nat) :=
  let (todo, f) := state
  if f.label.getD v 0 == 0 then
    (v :: todo, { f with label := f.label.set! v color, parent := f.parent.set! v u })
  else (todo, f)

@[expose] def explore (adj : Array (List Nat)) (color : Nat) :
    Nat → List Nat → Forest → Forest
  | 0, _, f => f
  | _ + 1, [], f => f
  | fuel + 1, u :: todo, f =>
    let (todo, f) := (adj.getD u []).foldl (discover color u) (todo, f)
    explore adj color fuel todo f

private def parentSound (adj : Array (List Nat)) (parent : Array Nat) : Prop :=
  ∀ v, let u := parent.getD v parent.size; u < parent.size → v ∈ adj.getD u []

private theorem parentSound_set {adj : Array (List Nat)} {parent : Array Nat} {u v : Nat}
    (h : parentSound adj parent) (edge : v ∈ adj.getD u []) :
    parentSound adj (parent.set! v u) := by
  intro w
  simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  by_cases hv : v = w
  · subst w
    by_cases hb : v < parent.size
    · simpa [hb] using (fun _ : u < parent.size ↦ edge)
    · simp [hb]
  · simpa [hv] using h w

private theorem discover_parentSound {adj : Array (List Nat)} {color u v : Nat}
    (state : List Nat × Forest) (h : parentSound adj state.2.parent)
    (edge : v ∈ adj.getD u []) : parentSound adj (discover color u state v).2.parent := by
  rcases state with ⟨todo, f⟩
  unfold discover
  dsimp only
  split
  · exact parentSound_set h edge
  · exact h

private theorem fold_discover_parentSound {adj : Array (List Nat)} {color u : Nat}
    (neighbors : List Nat) (state : List Nat × Forest)
    (h : parentSound adj state.2.parent) (hm : ∀ v ∈ neighbors, v ∈ adj.getD u []) :
    parentSound adj (neighbors.foldl (discover color u) state).2.parent := by
  induction neighbors generalizing state with
  | nil => exact h
  | cons v vs ih =>
    rw [List.foldl_cons]
    exact ih _ (discover_parentSound _ h (hm _ List.mem_cons_self))
      (fun w hw ↦ hm w (List.mem_cons_of_mem _ hw))

private theorem explore_parentSound (adj : Array (List Nat)) (color fuel : Nat)
    (todo : List Nat) (f : Forest) (h : parentSound adj f.parent) :
    parentSound adj (explore adj color fuel todo f).parent := by
  induction fuel generalizing todo f with
  | zero => exact h
  | succ fuel ih =>
    cases todo with
    | nil => exact h
    | cons u todo =>
      change parentSound adj (explore adj color fuel _ _).parent
      apply ih
      exact fold_discover_parentSound (adj.getD u []) _ h (fun _ hv ↦ hv)

@[expose] def forest (adj : Array (List Nat)) : Forest := Id.run do
  let n := adj.size
  let mut f : Forest := ⟨Array.replicate n 0, Array.replicate n n, 0⟩
  for s in [:n] do
    if f.label.getD s 0 == 0 then
      let color := f.count + 1
      f := explore adj color n [s] { f with label := f.label.set! s color, count := color }
  return f

@[expose] def compact (labels : Array Nat) (color : Nat) : Nat × Array (Option Nat) := Id.run do
  let mut next := 0
  let mut remap : Array (Option Nat) := Array.replicate labels.size none
  for v in [:labels.size] do
    if labels.getD v 0 == color then
      remap := remap.set! v (some next)
      next := next + 1
  return (next, remap)

@[expose] def keepComponent {α : Type*} (g : SearchState α) (low : List (IndexedEdge α))
    (labels : Array Nat) : SearchState α :=
  let (n, remap) := compact labels (labels.getD g.source 0)
  let edges : List (IndexedEdge α) := low.filterMap fun e ↦
    match remap.getD e.left none, remap.getD e.right none with
    | some u, some v => some ⟨u, v, e.key⟩
    | _, _ => none
  ⟨n, edges, (remap.getD g.source none).getD n, (remap.getD g.target none).getD n⟩

@[expose] def contractComponents {α : Type*} (g : SearchState α) (high : List (IndexedEdge α))
    (f : Forest) : SearchState α :=
  let component := fun u ↦ f.label.getD u 0 - 1
  let edges := high.filterMap fun e ↦
    let u := component e.left
    let v := component e.right
    if u == v then none else some ⟨u, v, e.key⟩
  ⟨f.count, edges, component g.source, component g.target⟩

@[expose] def reduceRound {α : Type*} (g : SearchState α) (low high : List (IndexedEdge α)) :
    SearchState α :=
  let f := forest (adjacency g.vertexCount low)
  if f.label.getD g.source 0 == f.label.getD g.target 0 then keepComponent g low f.label
  else contractComponents g high f

private theorem map_keys_filterMap_sublist {α : Type*} (xs : List (IndexedEdge α))
    (f : IndexedEdge α → Option (IndexedEdge α))
    (hf : ∀ e e', f e = some e' → e'.key = e.key) :
    ((xs.filterMap f).map IndexedEdge.key).Sublist (xs.map IndexedEdge.key) := by
  induction xs with
  | nil => exact .slnil
  | cons e es ih =>
    cases h : f e with
    | none => simpa [List.filterMap_cons, h] using List.Sublist.cons e.key ih
    | some e' => simpa [List.filterMap_cons, h, hf e e' h] using List.Sublist.cons_cons e.key ih

theorem keepComponent_keys_sublist {α : Type*} (g : SearchState α)
    (low : List (IndexedEdge α)) (labels : Array Nat) :
    (((keepComponent g low labels).edges).map IndexedEdge.key).Sublist
      (low.map IndexedEdge.key) := by
  unfold keepComponent
  generalize compact labels (labels.getD g.source 0) = remapped
  rcases remapped with ⟨n, remap⟩
  apply map_keys_filterMap_sublist
  intro e e' h
  split at h <;> first | cases h; rfl | contradiction

theorem contractComponents_keys_sublist {α : Type*} (g : SearchState α)
    (high : List (IndexedEdge α)) (f : Forest) :
    (((contractComponents g high f).edges).map IndexedEdge.key).Sublist
      (high.map IndexedEdge.key) := by
  unfold contractComponents
  apply map_keys_filterMap_sublist
  intro e e' h
  dsimp only at h
  split at h <;> first | cases h; rfl | contradiction

theorem reduceRound_shrinks {α : Type*} [LinearOrder α] (g : SearchState α)
    (hm : 2 ≤ g.edges.length) (hd : (g.edges.map IndexedEdge.key).Nodup) (pivot : α)
    (hp : (TimeM.medianOfMedians (g.edges.map IndexedEdge.key)
      ((g.edges.length - 1) / 2)).ret = some pivot) :
    let low := g.edges.filter (fun e ↦ decide (e.key ≤ pivot))
    let high := g.edges.filter (fun e ↦ decide (pivot < e.key))
    let child := reduceRound g low high
    3 * child.edges.length ≤ 2 * g.edges.length ∧ (child.edges.map IndexedEdge.key).Nodup := by
  dsimp only
  have rank := TimeM.medianOfMedians_set_rank hd hp
  rw [List.Nodup.card_eq_countP hd, List.countP_eq_length_filter, List.filter_map,
    List.length_map] at rank
  change (g.edges.filter (fun e ↦ decide (e.key ≤ pivot))).length =
    (g.edges.length - 1) / 2 + 1 at rank
  have hnot : (fun e : IndexedEdge α ↦ decide (¬decide (e.key ≤ pivot) = true)) =
      (fun e ↦ decide (pivot < e.key)) := by
    funext e
    by_cases h : e.key ≤ pivot
    · simp [h, not_lt.mpr h]
    · simp [h, lt_of_not_ge h]
  have partition := List.length_eq_countP_add_countP (l := g.edges)
    (fun e ↦ decide (e.key ≤ pivot))
  rw [hnot, List.countP_eq_length_filter, List.countP_eq_length_filter] at partition
  have lowNodup : ((g.edges.filter fun e ↦ decide (e.key ≤ pivot)).map IndexedEdge.key).Nodup := by
    change ((g.edges.filter ((fun x ↦ decide (x ≤ pivot)) ∘ IndexedEdge.key)).map
      IndexedEdge.key).Nodup
    rw [← List.filter_map]
    exact List.Nodup.filter _ hd
  have highNodup : ((g.edges.filter fun e ↦ decide (pivot < e.key)).map IndexedEdge.key).Nodup := by
    change ((g.edges.filter ((fun x ↦ decide (pivot < x)) ∘ IndexedEdge.key)).map
      IndexedEdge.key).Nodup
    rw [← List.filter_map]
    exact List.Nodup.filter _ hd
  let low := g.edges.filter (fun e ↦ decide (e.key ≤ pivot))
  let high := g.edges.filter (fun e ↦ decide (pivot < e.key))
  let f := forest (adjacency g.vertexCount low)
  change 3 * (reduceRound g low high).edges.length ≤ 2 * g.edges.length ∧
    ((reduceRound g low high).edges.map IndexedEdge.key).Nodup
  unfold reduceRound
  change 3 * (if f.label.getD g.source 0 == f.label.getD g.target 0 then
      keepComponent g low f.label else contractComponents g high f).edges.length ≤
      2 * g.edges.length ∧
    ((if f.label.getD g.source 0 == f.label.getD g.target 0 then
      keepComponent g low f.label else contractComponents g high f).edges.map IndexedEdge.key).Nodup
  by_cases h : (f.label.getD g.source 0 == f.label.getD g.target 0) = true
  · rw [ite_eq_left h]
    have hs := keepComponent_keys_sublist g low f.label
    refine ⟨?_, List.Nodup.sublist hs lowNodup⟩
    have hle := hs.length_le
    simp only [List.length_map] at hle
    change _ ≤ (g.edges.filter (fun e ↦ decide (e.key ≤ pivot))).length at hle
    omega
  · rw [ite_eq_right h]
    have hs := contractComponents_keys_sublist g high f
    refine ⟨?_, List.Nodup.sublist hs highNodup⟩
    have hle := hs.length_le
    simp only [List.length_map] at hle
    change _ ≤ (g.edges.filter (fun e ↦ decide (pivot < e.key))).length at hle
    omega

@[expose] def filterComparisons {α : Type*} (p : α → Bool) (xs : List α) :
    TimeM Nat (List α) :=
  ⟨xs.filter p, xs.length⟩

@[expose] def search {α : Type*} [LinearOrder α] : Nat → SearchState α → TimeM Nat (Option α)
  | 0, _ => pure none
  | fuel + 1, g =>
    match g.edges with
    | [] => pure none
    | [e] => pure (
      if (e.left == g.source && e.right == g.target) ||
          (e.right == g.source && e.left == g.target) then some e.key else none)
    | e₁ :: e₂ :: rest => do
      let keys := (e₁ :: e₂ :: rest).map IndexedEdge.key
      let median ← TimeM.medianOfMedians keys ((keys.length - 1) / 2)
      match median with
      | none => return none
      | some pivot =>
        let low ← filterComparisons (fun e ↦ decide (e.key ≤ pivot)) g.edges
        let high ← filterComparisons (fun e ↦ decide (pivot < e.key)) g.edges
        let child := reduceRound g low high
        if 3 * child.edges.length ≤ 2 * g.edges.length then search fuel child else pure none

private theorem comparison_round_le {α : Type*} {m base : Nat}
    {child : SearchState α} {next : TimeM Nat (Option α)} (hbase : base ≤ 80 * m)
    (hnext : next.time ≤ 246 * child.edges.length) :
    base + (m + (m + (if 3 * child.edges.length ≤ 2 * m then next else pure none).time)) ≤
      246 * m := by
  split
  · omega
  · simp only [TimeM.time_pure]
    omega

private theorem search_comparisons_le {α : Type*} [LinearOrder α] (fuel : Nat)
    (g : SearchState α) : (search fuel g).time ≤ 246 * g.edges.length := by
  induction fuel generalizing g with
  | zero => simp [search]
  | succ fuel ih =>
    cases h : g.edges with
    | nil => simp [search, h]
    | cons e rest =>
      cases rest with
      | nil => simp [search, h]
      | cons e₂ rest =>
        simp only [search, h, TimeM.time_bind, filterComparisons, List.length_map]
        split
        · have hc := TimeM.medianOfMedians_time ((e :: e₂ :: rest).map IndexedEdge.key)
              (((e :: e₂ :: rest).length - 1) / 2)
          simp only [List.length_map, TimeM.time_pure] at hc ⊢
          omega
        · simp only [TimeM.time_bind]
          have hc := TimeM.medianOfMedians_time ((e :: e₂ :: rest).map IndexedEdge.key)
            (((e :: e₂ :: rest).length - 1) / 2)
          simp only [List.length_map] at hc
          apply comparison_round_le hc
          exact ih _

@[expose] def recover (parents : Array Nat) (source : Nat) :
    Nat → Nat → List Nat → Option (List Nat)
  | 0, _, _ => none
  | fuel + 1, v, path =>
    if v == source then some (v :: path)
    else
      let u := parents.getD v parents.size
      if u < parents.size then recover parents source fuel u (v :: path) else none

private theorem recover_sound {R : Nat → Nat → Prop} (parents : Array Nat) (source : Nat)
    (edge : ∀ v, let u := parents.getD v parents.size; u < parents.size → R u v)
    {fuel current : Nat} {suffix result : List Nat} (chain : (current :: suffix).IsChain R)
    (done : recover parents source fuel current suffix = some result) :
    result.head? = some source ∧ result.getLast? = (current :: suffix).getLast? ∧
      result.IsChain R := by
  induction fuel generalizing current suffix result with
  | zero => simp [recover] at done
  | succ fuel ih =>
    simp only [recover] at done
    split at done
    · rename_i hs
      have hv : current = source := beq_iff_eq.mp hs
      obtain rfl := Option.some.inj done
      exact ⟨by simp [hv], rfl, chain⟩
    · split at done
      · rename_i hu
        let u := parents.getD current parents.size
        have hchain : (u :: current :: suffix).IsChain R := chain.cons (by
          intro v hv
          have hh : current = v := by simpa using hv
          rw [← hh]
          exact edge _ hu)
        have ⟨hstart, hend, hchain'⟩ := ih hchain done
        exact ⟨hstart, by simpa using hend, hchain'⟩
      · simp at done

@[expose] def pathAtCutoff {α : Type*} (g : SearchState α) (low : List (IndexedEdge α)) :
    Option (List Nat) :=
  let adj := adjacency g.vertexCount low
  let f : Forest := ⟨(Array.replicate g.vertexCount 0).set! g.source 1,
    Array.replicate g.vertexCount g.vertexCount, 1⟩
  let f := explore adj 1 g.vertexCount [g.source] f
  recover f.parent g.source g.vertexCount g.target []

theorem adjacency_size {α : Type*} (n : Nat) (edges : List (IndexedEdge α)) :
    (adjacency n edges).size = n := by
  have fold_size (adj : Array (List Nat)) :
      (edges.foldl addToAdjacency adj).size = adj.size := by
    induction edges generalizing adj with
    | nil => rfl
    | cons e es ih => rw [List.foldl_cons, ih]; simp [addToAdjacency]
  simp [adjacency, fold_size]

theorem incident_of_mem_adjacency {α : Type*} (edges : List (IndexedEdge α))
    {n u v : Nat} (hm : v ∈ (adjacency n edges).getD u []) : ∃ e ∈ edges, incident e u v := by
  by_cases hu : u < n
  · exact (mem_adjacency_iff edges hu).mp hm
  · rw [Array.getD_eq_getD_getElem?, Array.getD_getElem?] at hm
    simp only [adjacency_size, dite_eq_right hu, List.not_mem_nil] at hm

private theorem parentSound_replicate (adj : Array (List Nat)) (n : Nat) :
    parentSound adj (Array.replicate n n) := by
  intro v
  simp only [Array.size_replicate, Array.getD_eq_getD_getElem?, Array.getD_getElem?]
  by_cases hv : v < n <;> simp [hv]

private theorem pathAtCutoff_sound {α : Type*} (g : SearchState α) (low : List (IndexedEdge α))
    {path : List Nat} (h : pathAtCutoff g low = some path) :
    path.head? = some g.source ∧ path.getLast? = some g.target ∧
      path.IsChain (fun u v ↦ ∃ e ∈ low, incident e u v) := by
  let adj := adjacency g.vertexCount low
  let f : Forest := ⟨(Array.replicate g.vertexCount 0).set! g.source 1,
    Array.replicate g.vertexCount g.vertexCount, 1⟩
  let parent := (explore adj 1 g.vertexCount [g.source] f).parent
  have edges : parentSound adj parent :=
    explore_parentSound adj 1 g.vertexCount [g.source] f (parentSound_replicate _ _)
  change recover parent g.source g.vertexCount g.target [] = some path at h
  obtain ⟨hs, ht, chain⟩ := recover_sound (R := fun u v ↦ v ∈ adj.getD u [])
    parent g.source edges (List.isChain_singleton _) h
  exact ⟨hs, by simpa using ht, chain.imp fun _ _ hab ↦ incident_of_mem_adjacency low hab⟩

/-- Select a cutoff by lower-median deletion and contraction, then recover the vertex path
in the original graph at the cutoff. Completeness requires in-range endpoints, distinct source
and target, and distinct edge keys. Use `bottleneckPathLinear` for ties and coincident endpoints.
Charge the median selector's comparisons and one
weight comparison per entry in each filter pass. Vertex indexing and traversal do not
charge weight comparisons. A recursive round is entered only when its edge count satisfies
the two-thirds shrink inequality. -/
@[expose] def bottleneckPathCounted {α : Type*} [LinearOrder α] (g : SearchState α) :
    TimeM Nat (Option (α × List Nat)) := do
  if g.source == g.target || g.source ≥ g.vertexCount || g.target ≥ g.vertexCount ||
      g.edges.any (fun e ↦ e.left ≥ g.vertexCount || e.right ≥ g.vertexCount) then return none
  else
    let cutoff ← search (g.edges.length + 1) g
    match cutoff with
    | none => return none
    | some x =>
      let low ← filterComparisons (fun e ↦ decide (e.key ≤ x)) g.edges
      return match pathAtCutoff g low with
        | none => none
        | some path => some (x, path)

private theorem bottleneckPathCounted_path_sound {α : Type*} [LinearOrder α] (g : SearchState α)
    {cutoff : α} {path : List Nat} (h : (bottleneckPathCounted g).ret = some (cutoff, path)) :
    path.head? = some g.source ∧ path.getLast? = some g.target ∧
      path.IsChain (fun u v ↦ ∃ e ∈ g.edges, e.key ≤ cutoff ∧ incident e u v) := by
  unfold bottleneckPathCounted at h
  split at h
  · simp at h
  · rw [TimeM.ret_bind] at h
    split at h
    · simp at h
    · rename_i key hkey
      simp only [TimeM.ret_bind, filterComparisons, TimeM.ret_pure] at h
      split at h
      · contradiction
      · rename_i found hfound
        cases h
        obtain ⟨hs, ht, edges⟩ := pathAtCutoff_sound g _ hfound
        refine ⟨hs, ht, edges.imp fun u v huv ↦ ?_⟩
        obtain ⟨e, he, hv⟩ := huv
        simp only [List.mem_filter, decide_eq_true_eq] at he
        exact ⟨e, he.1, he.2, hv⟩

/- The selected key and vertex path, without the comparison count. -/
@[expose] def bottleneckPath {α : Type*} [LinearOrder α] (g : SearchState α) :
    Option (α × List Nat) :=
  (bottleneckPathCounted g).ret

/-- There are at most `247 * m` weight comparisons in the counted search on `m` edges,
including the final filter for the path traversal. This bound counts only comparisons of
edge keys, not vertex-level operations. -/
theorem bottleneckPathCounted_comparisons_le {α : Type*} [LinearOrder α] (g : SearchState α) :
    (bottleneckPathCounted g).time ≤ 247 * g.edges.length := by
  unfold bottleneckPathCounted
  split
  · simp
  · rw [TimeM.time_bind]
    have h := search_comparisons_le (g.edges.length + 1) g
    split <;> simp only [TimeM.time_pure, TimeM.time_bind, filterComparisons] <;> omega

/- Assign each edge its input position as a tie-breaking comparison key. -/
@[expose] def indexedEdges {α : Type*} (xs : List (IndexedEdge α)) (start : Nat := 0) :
    List (IndexedEdge (α ×ₗ Nat)) :=
  (xs.zipIdx start).map fun p ↦ ⟨p.1.left, p.1.right, toLex (p.1.key, p.2)⟩

private theorem index_le_of_mem_zipIdx {α : Type*} (xs : List α) (n : Nat) (x : α × Nat)
    (hm : x ∈ xs.zipIdx n) : n ≤ x.2 := by
  induction xs generalizing n with
  | nil => simp at hm
  | cons a xs ih =>
    rw [List.zipIdx_cons] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact le_rfl
    · exact (Nat.le_succ _).trans (ih (n + 1) hm)

/- Ties in input weights do not produce duplicate comparison keys. -/
theorem indexedEdges_keys_nodup {α : Type*} (xs : List (IndexedEdge α)) (start : Nat) :
    ((indexedEdges xs start).map IndexedEdge.key).Nodup := by
  induction xs generalizing start with
  | nil => exact List.nodup_nil
  | cons e es ih =>
    change (toLex (e.key, start) :: ((indexedEdges es (start + 1)).map IndexedEdge.key)).Nodup
    refine List.nodup_cons.mpr ⟨?_, ih (start + 1)⟩
    intro h
    simp only [indexedEdges, List.map_map] at h
    obtain ⟨x, hx, heq⟩ := List.mem_map.mp h
    have hl := index_le_of_mem_zipIdx es (start + 1) x hx
    have hk : (x.1.key, x.2) = (e.key, start) := toLex.injective heq
    have hi : x.2 = start := congrArg Prod.snd hk
    omega

/- Search from one in-range vertex to another using input positions to break ties, and
return the original weight and the path in the original vertex numbering. The path from
an in-range vertex to itself has bottom cutoff and no edges. -/
@[expose] def bottleneckPathRefined {α : Type*} [LinearOrder α] (g : SearchState α) :
    Option (WithBot α × List Nat) := do
  if g.source = g.target then
    if g.source < g.vertexCount then some (⊥, [g.source]) else none
  else
    let (key, path) ← bottleneckPath ⟨g.vertexCount, indexedEdges g.edges, g.source, g.target⟩
    pure ((ofLex key).1, path)

end Cslib.Algorithms.Lean.BottleneckSearch

/-! ### Component labels of the low-edge forest

The theorems below are about the executable `adjacency`, `discover`, `explore` and `forest`
above, unchanged. An exploration of one colour keeps a worklist of labelled vertices whose
neighbours may still be unlabelled; a vertex leaves the worklist only after all its neighbours
have labels. The fuel argument charges each round to one worklist entry, and each entry to
one previously unlabelled vertex.
-/

namespace Cslib.Algorithms.Lean.BottleneckSearch

/- The number of in-range vertices with the unlabelled value `0`. -/
@[expose] def unlabeledCount (label : Array Nat) : Nat :=
  ((Finset.range label.size).filter fun v ↦ label.getD v 0 = 0).card

private theorem getD_set! {β : Type*} (l : Array β) (i : Nat) (x d : β) (w : Nat) :
    (l.set! i x).getD w d = if i = w ∧ i < l.size then x else l.getD w d := by
  simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  by_cases h : i = w
  · subst h; by_cases hb : i < l.size <;> simp [hb]
  · simp [h]

private theorem lt_size_of_getD_ne_zero {l : Array Nat} {v : Nat} (h : l.getD v 0 ≠ 0) :
    v < l.size := by
  by_contra hv
  apply h
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hv)]

private theorem unlabeledCount_le (l : Array Nat) : unlabeledCount l ≤ l.size :=
  (Finset.card_filter_le _ _).trans (by simp)

private theorem unlabeledCount_set {l : Array Nat} {v c : Nat} (hv : v < l.size)
    (h0 : l.getD v 0 = 0) (hc : c ≠ 0) : unlabeledCount (l.set! v c) + 1 = unlabeledCount l := by
  have hset : ((Finset.range (l.set! v c).size).filter fun w ↦ (l.set! v c).getD w 0 = 0) =
      ((Finset.range l.size).filter fun w ↦ l.getD w 0 = 0).erase v := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, getD_set!, Array.size_set!]
    by_cases hw : v = w
    · subst hw; simp [hv, hc]
    · simp [hw, Ne.symm hw]
  have hmem : v ∈ (Finset.range l.size).filter fun w ↦ l.getD w 0 = 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, h0⟩
  unfold unlabeledCount
  rw [hset, Finset.card_erase_of_mem hmem]
  have := Finset.card_pos.mpr ⟨v, hmem⟩
  omega

theorem discover_zero {c u v : Nat} {todo : List Nat} {f : Forest}
    (h : f.label.getD v 0 = 0) : discover c u (todo, f) v =
      (v :: todo, { f with label := f.label.set! v c, parent := f.parent.set! v u }) := by
  unfold discover
  exact ite_eq_left (by rw [beq_iff_eq]; exact h)

theorem discover_ne_zero {c u v : Nat} {todo : List Nat} {f : Forest}
    (h : f.label.getD v 0 ≠ 0) : discover c u (todo, f) v = (todo, f) := by
  unfold discover
  exact ite_eq_right (by rw [beq_iff_eq]; exact h)

/- What a pass of `discover` over the neighbour list `ns` does to the worklist and labels. -/
structure DiscoverSpec (c : Nat) (ns todo : List Nat) (f : Forest)
    (r : List Nat × Forest) : Prop where
  size : r.2.label.size = f.label.size
  count : r.2.count = f.count
  keep : ∀ w ∈ todo, w ∈ r.1
  pushed : ∀ w ∈ r.1, w ∈ todo ∨ r.2.label.getD w 0 = c
  frame : ∀ v, r.2.label.getD v 0 = f.label.getD v 0 ∨
    (f.label.getD v 0 = 0 ∧ r.2.label.getD v 0 = c ∧ v ∈ r.1 ∧ v ∈ ns)
  done : ∀ v ∈ ns, r.2.label.getD v 0 ≠ 0
  measure : r.1.length + unlabeledCount r.2.label = todo.length + unlabeledCount f.label

theorem fold_discover_spec {c u : Nat} (hc : c ≠ 0) (ns todo : List Nat) (f : Forest)
    (hns : ∀ v ∈ ns, v < f.label.size) :
    DiscoverSpec c ns todo f (ns.foldl (discover c u) (todo, f)) := by
  induction ns generalizing todo f with
  | nil =>
    exact ⟨rfl, rfl, fun _ h ↦ h, fun _ h ↦ Or.inl h, fun _ ↦ Or.inl rfl, by simp, rfl⟩
  | cons v vs ih =>
    rw [List.foldl_cons]
    have hv : v < f.label.size := hns v List.mem_cons_self
    by_cases h0 : f.label.getD v 0 = 0
    · rw [discover_zero h0]
      let f' : Forest := { f with label := f.label.set! v c, parent := f.parent.set! v u }
      have hsize : f'.label.size = f.label.size := Array.size_set! _ _ _
      have hlab (w : Nat) : f'.label.getD w 0 = if v = w then c else f.label.getD w 0 := by
        change (f.label.set! v c).getD w 0 = _
        rw [getD_set!]
        by_cases hw : v = w
        · rw [ite_eq_left ⟨hw, hv⟩, ite_eq_left hw]
        · rw [ite_eq_right (fun h ↦ hw h.1), ite_eq_right hw]
      have spec := ih (v :: todo) f' fun w hw ↦ hsize ▸ hns w (List.mem_cons_of_mem _ hw)
      change DiscoverSpec c vs (v :: todo) f' (vs.foldl (discover c u) (v :: todo, f')) at spec
      generalize vs.foldl (discover c u) (v :: todo, f') = r at spec ⊢
      have hrv : r.2.label.getD v 0 = c := by
        rcases spec.frame v with h | ⟨h, _⟩
        · rw [h, hlab, ite_eq_left rfl]
        · rw [hlab, ite_eq_left rfl] at h; exact absurd h hc
      refine ⟨spec.size.trans hsize, spec.count, fun w hw ↦ spec.keep w (List.mem_cons_of_mem _ hw),
        ?_, ?_, ?_, ?_⟩
      · intro w hw
        rcases spec.pushed w hw with h | h
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inr hrv
          · exact Or.inl h
        · exact Or.inr h
      · intro w
        by_cases hw : v = w
        · subst hw
          exact Or.inr ⟨h0, hrv, spec.keep _ List.mem_cons_self, List.mem_cons_self⟩
        · rcases spec.frame w with h | ⟨h1, h2, h3, h4⟩
          · left; rw [h, hlab, ite_eq_right hw]
          · right; rw [hlab, ite_eq_right hw] at h1
            exact ⟨h1, h2, h3, List.mem_cons_of_mem _ h4⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · rw [hrv]; exact hc
        · exact spec.done w hw
      · have hcount := unlabeledCount_set hv h0 hc
        have hm := spec.measure
        change r.1.length + unlabeledCount r.2.label = (v :: todo).length +
          unlabeledCount (f.label.set! v c) at hm
        simp only [List.length_cons] at hm
        omega
    · rw [discover_ne_zero h0]
      have spec := ih todo f fun w hw ↦ hns w (List.mem_cons_of_mem _ hw)
      refine ⟨spec.size, spec.count, spec.keep, spec.pushed, ?_, ?_, spec.measure⟩
      · intro w
        rcases spec.frame w with h | ⟨h1, h2, h3, h4⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2, h3, List.mem_cons_of_mem _ h4⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · rcases spec.frame w with h | ⟨h1, _⟩
          · rw [h]; exact h0
          · exact absurd h1 h0
        · exact spec.done w hw

/-- What `explore` guarantees for colour `c` from start vertex `s`. -/
private structure ExploreSpec (adj : Array (List Nat)) (c s : Nat) (f f' : Forest) : Prop where
  size : f'.label.size = adj.size
  count : f'.count = f.count
  frame : ∀ v, f'.label.getD v 0 = f.label.getD v 0 ∨
    (f.label.getD v 0 = 0 ∧ f'.label.getD v 0 = c)
  sound : ∀ v, f'.label.getD v 0 = c → Relation.ReflTransGen (fun a b ↦ b ∈ adj.getD a []) s v
  closed : ∀ u, f'.label.getD u 0 = c → ∀ v ∈ adj.getD u [], f'.label.getD v 0 ≠ 0

private theorem explore_spec {adj : Array (List Nat)}
    (hrange : ∀ u v, v ∈ adj.getD u [] → v < adj.size) {c s : Nat} (hc : c ≠ 0)
    (fuel : Nat) (todo : List Nat) (f : Forest) (hsize : f.label.size = adj.size)
    (htodo : ∀ u ∈ todo, f.label.getD u 0 = c)
    (hsound : ∀ v, f.label.getD v 0 = c →
      Relation.ReflTransGen (fun a b ↦ b ∈ adj.getD a []) s v)
    (hfront : ∀ u, f.label.getD u 0 = c → u ∉ todo → ∀ v ∈ adj.getD u [], f.label.getD v 0 ≠ 0)
    (hfuel : todo.length + unlabeledCount f.label ≤ fuel) :
    ExploreSpec adj c s f (explore adj c fuel todo f) := by
  induction fuel generalizing todo f with
  | zero =>
    have : todo = [] := by
      cases todo with
      | nil => rfl
      | cons _ _ => simp at hfuel
    subst this
    exact ⟨hsize, rfl, fun _ ↦ Or.inl rfl, hsound, fun u hu ↦ hfront u hu List.not_mem_nil⟩
  | succ fuel ih =>
    cases todo with
    | nil =>
      exact ⟨hsize, rfl, fun _ ↦ Or.inl rfl, hsound, fun u hu ↦ hfront u hu List.not_mem_nil⟩
    | cons u todo =>
      have hu : f.label.getD u 0 = c := htodo u List.mem_cons_self
      have spec := fold_discover_spec (u := u) hc (adj.getD u []) todo f
        fun v hv ↦ hsize ▸ hrange u v hv
      change ExploreSpec adj c s f
        (match (adj.getD u []).foldl (discover c u) (todo, f) with
          | (todo, f) => explore adj c fuel todo f)
      generalize (adj.getD u []).foldl (discover c u) (todo, f) = r at spec ⊢
      obtain ⟨todo₁, f₁⟩ := r
      have keep (v : Nat) (hv : f.label.getD v 0 ≠ 0) : f₁.label.getD v 0 = f.label.getD v 0 := by
        rcases spec.frame v with h | ⟨h, _⟩
        · exact h
        · exact absurd h hv
      have next := ih todo₁ f₁ (spec.size.trans hsize) ?todo ?sound ?front ?fuel
      · refine ⟨next.size, next.count.trans spec.count, ?_, next.sound, next.closed⟩
        intro v
        rcases next.frame v with h | ⟨h, h'⟩ <;> rcases spec.frame v with k | ⟨k, k', _⟩
        · exact Or.inl (h.trans k)
        · exact Or.inr ⟨k, h.trans k'⟩
        · exact Or.inr ⟨k ▸ h, h'⟩
        · exact Or.inr ⟨k, h'⟩
      case todo =>
        intro w hw
        rcases spec.pushed w hw with h | h
        · have hw' := htodo w (List.mem_cons_of_mem _ h)
          rw [keep w (hw' ▸ hc), hw']
        · exact h
      case sound =>
        intro v hv
        rcases spec.frame v with h | ⟨_, _, _, h⟩
        · exact hsound v (h ▸ hv)
        · exact (hsound u hu).tail h
      case front =>
        intro w hw hwt v hv
        by_cases hwu : w = u
        · subst hwu; exact spec.done v hv
        · rcases spec.frame w with h | ⟨_, _, h, _⟩
          · have hwt' : w ∉ u :: todo := by
              intro hm
              rcases List.mem_cons.mp hm with hm | hm
              · exact hwu hm
              · exact hwt (spec.keep w hm)
            have hv0 := hfront w (h ▸ hw) hwt' v hv
            rw [keep v hv0]; exact hv0
          · exact absurd h hwt
      case fuel =>
        have := spec.measure
        dsimp only at this
        simp only [List.length_cons] at hfuel
        omega

/- One iteration of the outer loop of `forest`. -/
@[expose] def forestStep (adj : Array (List Nat)) (f : Forest) (s : Nat) : Forest :=
  if f.label.getD s 0 == 0 then
    explore adj (f.count + 1) adj.size [s]
      { f with label := f.label.set! s (f.count + 1), count := f.count + 1 }
  else f

theorem forest_eq_foldl (adj : Array (List Nat)) :
    forest adj = (List.range' 0 adj.size).foldl (forestStep adj)
      ⟨Array.replicate adj.size 0, Array.replicate adj.size adj.size, 0⟩ := by
  unfold forest
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, bind_pure,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  generalize List.range' 0 adj.size = l
  generalize (⟨Array.replicate adj.size 0, Array.replicate adj.size adj.size, 0⟩ : Forest) = init
  induction l generalizing init with
  | nil => rfl
  | cons s l ih =>
    simp only [List.forIn_cons, List.foldl_cons]
    unfold forestStep
    split <;> exact ih _

/-- Invariant of the outer loop of `forest`: nonzero colours are closed, connected and used. -/
private structure LabelInv (adj : Array (List Nat)) (f : Forest) : Prop where
  size : f.label.size = adj.size
  le_count : ∀ v, f.label.getD v 0 ≤ f.count
  closed : ∀ u v, f.label.getD u 0 ≠ 0 → v ∈ adj.getD u [] →
    f.label.getD v 0 = f.label.getD u 0
  sound : ∀ u v, f.label.getD u 0 ≠ 0 → f.label.getD u 0 = f.label.getD v 0 →
    Relation.ReflTransGen (fun a b ↦ b ∈ adj.getD a []) u v
  used : ∀ c, 0 < c → c ≤ f.count → ∃ v, f.label.getD v 0 = c

private theorem forestStep_spec {adj : Array (List Nat)}
    (hrange : ∀ u v, v ∈ adj.getD u [] → v < adj.size)
    (hsymm : ∀ u v, v ∈ adj.getD u [] → u ∈ adj.getD v [])
    {f : Forest} (hinv : LabelInv adj f) {s : Nat} (hs : s < adj.size) :
    LabelInv adj (forestStep adj f s) ∧
      (∀ v, f.label.getD v 0 ≠ 0 → (forestStep adj f s).label.getD v 0 = f.label.getD v 0) ∧
      (forestStep adj f s).label.getD s 0 ≠ 0 := by
  unfold forestStep
  by_cases h0 : f.label.getD s 0 = 0
  · rw [ite_eq_left (by rw [beq_iff_eq]; exact h0)]
    let c := f.count + 1
    let f₁ : Forest := { f with label := f.label.set! s c, count := c }
    have hc : c ≠ 0 := Nat.succ_ne_zero _
    have hs' : s < f.label.size := hinv.size ▸ hs
    have hlab₁ (w : Nat) : f₁.label.getD w 0 = if s = w then c else f.label.getD w 0 := by
      change (f.label.set! s c).getD w 0 = _
      rw [getD_set!]
      by_cases hw : s = w
      · rw [ite_eq_left ⟨hw, hs'⟩, ite_eq_left hw]
      · rw [ite_eq_right (fun h ↦ hw h.1), ite_eq_right hw]
    have hold (w : Nat) : f.label.getD w 0 < c := Nat.lt_succ_of_le (hinv.le_count w)
    have only_s (w : Nat) (hw : f₁.label.getD w 0 = c) : w = s := by
      rw [hlab₁] at hw
      by_cases hsw : s = w
      · exact hsw.symm
      · rw [ite_eq_right hsw] at hw; exact absurd hw (Nat.ne_of_lt (hold w))
    have spec := explore_spec (s := s) hrange hc adj.size [s] f₁
      ((Array.size_set! _ _ _).trans hinv.size)
      (by intro u hu; rw [List.mem_singleton.mp hu, hlab₁, ite_eq_left rfl])
      (by intro v hv; rw [only_s v hv])
      (by intro u hu hus; exact absurd (List.mem_singleton.mpr (only_s u hu)) hus)
      (by
        have h1 := unlabeledCount_set hs' h0 hc
        have h2 := unlabeledCount_le f.label
        change 1 + unlabeledCount (f.label.set! s c) ≤ adj.size
        rw [hinv.size] at h2
        omega)
    change LabelInv adj (explore adj c adj.size [s] f₁) ∧
      (∀ v, f.label.getD v 0 ≠ 0 → (explore adj c adj.size [s] f₁).label.getD v 0 =
        f.label.getD v 0) ∧ (explore adj c adj.size [s] f₁).label.getD s 0 ≠ 0
    generalize explore adj c adj.size [s] f₁ = f' at spec ⊢
    -- Labels after this exploration: old labels are kept, unlabelled ones may get colour `c`.
    have frame (v : Nat) : f'.label.getD v 0 = f.label.getD v 0 ∨
        (f.label.getD v 0 = 0 ∧ f'.label.getD v 0 = c) := by
      rcases spec.frame v with h | ⟨h, h'⟩
      · by_cases hsv : s = v
        · subst hsv; right; rw [h, hlab₁, ite_eq_left rfl]; exact ⟨h0, rfl⟩
        · left; rw [h, hlab₁, ite_eq_right hsv]
      · rw [hlab₁] at h
        by_cases hsv : s = v
        · rw [ite_eq_left hsv] at h; exact absurd h hc
        · rw [ite_eq_right hsv] at h; exact Or.inr ⟨h, h'⟩
    have hfs : f'.label.getD s 0 = c := by
      rcases spec.frame s with h | ⟨h, _⟩
      · rw [h, hlab₁, ite_eq_left rfl]
      · rw [hlab₁, ite_eq_left rfl] at h; exact absurd h hc
    have keep (v : Nat) (hv : f.label.getD v 0 ≠ 0) : f'.label.getD v 0 = f.label.getD v 0 := by
      rcases frame v with h | ⟨h, _⟩
      · exact h
      · exact absurd h hv
    refine ⟨⟨spec.size, ?_, ?_, ?_, ?_⟩, keep, by rw [hfs]; exact hc⟩
    · intro v
      rw [spec.count]
      rcases frame v with h | ⟨_, h⟩
      · rw [h]; exact Nat.le_of_lt (hold v)
      · rw [h]
    · intro u v hu hv
      rcases frame u with h | ⟨hu0, hu'⟩
      · have hu0 : f.label.getD u 0 ≠ 0 := h ▸ hu
        have hv' := hinv.closed u v hu0 hv
        rw [keep v (hv' ▸ hu0), hv', h]
      · have hv0 := spec.closed u hu' v hv
        rcases frame v with h | ⟨_, h⟩
        · have hvu := hinv.closed v u (h ▸ hv0) (hsymm u v hv)
          rw [hu0] at hvu
          exact absurd (h.trans hvu.symm) hv0
        · rw [h, hu']
    · intro u v hu huv
      rcases frame u with hu' | ⟨_, hu'⟩ <;> rcases frame v with hv' | ⟨_, hv'⟩
      · exact hinv.sound u v (hu' ▸ hu) (hu'.symm.trans (huv.trans hv'))
      · exact absurd (hu'.symm.trans (huv.trans hv')) (Nat.ne_of_lt (hold u))
      · exact absurd (hv'.symm.trans (huv.symm.trans hu')) (Nat.ne_of_lt (hold v))
      · have hrev := Relation.ReflTransGen.swap u s (spec.sound u hu')
        have hback := Relation.ReflTransGen.mono (fun a b h ↦ hsymm b a h) u s hrev
        exact hback.trans (spec.sound v hv')
    · intro d hd hdc
      rw [spec.count] at hdc
      by_cases hdc' : d = c
      · exact ⟨s, hfs.trans hdc'.symm⟩
      · obtain ⟨v, hv⟩ := hinv.used d hd (by
          change d ≤ f.count + 1 at hdc
          change ¬d = f.count + 1 at hdc'
          omega)
        exact ⟨v, (keep v (hv ▸ Nat.pos_iff_ne_zero.mp hd)).trans hv⟩
  · rw [ite_eq_right (by rw [beq_iff_eq]; exact h0)]
    exact ⟨hinv, fun _ _ ↦ rfl, h0⟩

private theorem foldl_forestStep_spec {adj : Array (List Nat)}
    (hrange : ∀ u v, v ∈ adj.getD u [] → v < adj.size)
    (hsymm : ∀ u v, v ∈ adj.getD u [] → u ∈ adj.getD v []) (l : List Nat)
    (hl : ∀ x ∈ l, x < adj.size) (f : Forest) (hinv : LabelInv adj f) :
    LabelInv adj (l.foldl (forestStep adj) f) ∧
      (∀ v, f.label.getD v 0 ≠ 0 → (l.foldl (forestStep adj) f).label.getD v 0 =
        f.label.getD v 0) ∧
      ∀ x ∈ l, (l.foldl (forestStep adj) f).label.getD x 0 ≠ 0 := by
  induction l generalizing f with
  | nil => exact ⟨hinv, fun _ _ ↦ rfl, by simp⟩
  | cons s l ih =>
    rw [List.foldl_cons]
    obtain ⟨hinv₁, keep₁, hs₁⟩ := forestStep_spec hrange hsymm hinv (hl s List.mem_cons_self)
    obtain ⟨hinv₂, keep₂, hl₂⟩ := ih (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)) _ hinv₁
    refine ⟨hinv₂, fun v hv ↦ ?_, fun x hx ↦ ?_⟩
    · have h₁ := keep₁ v hv
      exact (keep₂ v (h₁ ▸ hv)).trans h₁
    · rcases List.mem_cons.mp hx with rfl | hx
      · rw [keep₂ x hs₁]; exact hs₁
      · exact hl₂ x hx

private theorem getD_replicate_zero (n v : Nat) : (Array.replicate n 0).getD v 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

/-- The label invariant at the end of `forest`, where every vertex has a nonzero label. -/
private theorem forest_spec {adj : Array (List Nat)}
    (hrange : ∀ u v, v ∈ adj.getD u [] → v < adj.size)
    (hsymm : ∀ u v, v ∈ adj.getD u [] → u ∈ adj.getD v []) :
    LabelInv adj (forest adj) ∧ ∀ v < adj.size, (forest adj).label.getD v 0 ≠ 0 := by
  rw [forest_eq_foldl]
  have init : LabelInv adj ⟨Array.replicate adj.size 0, Array.replicate adj.size adj.size, 0⟩ :=
    ⟨Array.size_replicate .., fun v ↦ (getD_replicate_zero _ v).le,
      fun u _ hu _ ↦ absurd (getD_replicate_zero _ u) hu,
      fun u _ hu _ ↦ absurd (getD_replicate_zero _ u) hu,
      fun _ hc hc' ↦ absurd hc' (Nat.not_le_of_lt hc)⟩
  obtain ⟨hinv, _, hall⟩ := foldl_forestStep_spec hrange hsymm (List.range' 0 adj.size)
    (fun x hx ↦ by simpa using (List.mem_range'_1.mp hx).2) _ init
  exact ⟨hinv, fun v hv ↦ hall v (List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa using hv⟩)⟩

/-- **Component labels are exactly connectivity.** For a symmetric adjacency array whose stored
neighbours are in range, `forest` gives every vertex a label from `1` to `count`, every such
label is used, and two in-range vertices get the same label exactly when they are joined by a
chain of stored adjacencies. -/
private theorem forest_labels {adj : Array (List Nat)}
    (hrange : ∀ u v, v ∈ adj.getD u [] → v < adj.size)
    (hsymm : ∀ u v, v ∈ adj.getD u [] → u ∈ adj.getD v []) :
    (forest adj).label.size = adj.size ∧
      (∀ v < adj.size, 0 < (forest adj).label.getD v 0 ∧
        (forest adj).label.getD v 0 ≤ (forest adj).count) ∧
      (∀ c, 0 < c → c ≤ (forest adj).count → ∃ v < adj.size, (forest adj).label.getD v 0 = c) ∧
      ∀ u v, u < adj.size → ((forest adj).label.getD u 0 = (forest adj).label.getD v 0 ↔
        Relation.ReflTransGen (fun a b ↦ b ∈ adj.getD a []) u v) := by
  obtain ⟨hinv, hall⟩ := forest_spec hrange hsymm
  refine ⟨hinv.size, fun v hv ↦ ⟨Nat.pos_of_ne_zero (hall v hv), hinv.le_count v⟩, ?_, ?_⟩
  · intro c hc hcc
    obtain ⟨v, hv⟩ := hinv.used c hc hcc
    exact ⟨v, hinv.size ▸ lt_size_of_getD_ne_zero (hv ▸ Nat.pos_iff_ne_zero.mp hc), hv⟩
  · intro u v hu
    constructor
    · exact hinv.sound u v (hall u hu)
    · intro h
      induction h with
      | refl => rfl
      | tail _ hbc ih => exact ih.trans (hinv.closed _ _ (ih ▸ hall u hu) hbc).symm

end Cslib.Algorithms.Lean.BottleneckSearch

/-! ### The low-edge graph and the contraction branch of `reduceRound` -/

namespace Cslib.Algorithms.Lean.BottleneckSearch

/- Two vertices are joined by an edge of the list whose key is at most `b`. -/
@[expose] def JoinedAtMost {α : Type*} [LinearOrder α] (edges : List (IndexedEdge α)) (b : α)
    (u v : Nat) : Prop :=
  ∃ e ∈ edges, e.key ≤ b ∧ incident e u v

theorem incident_symm {α : Type*} {e : IndexedEdge α} {u v : Nat} (h : incident e u v) :
    incident e v u := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩

theorem incident_left_lt {α : Type*} {n : Nat} {e : IndexedEdge α}
    (he : e.left < n ∧ e.right < n) {u v : Nat} (h : incident e u v) : u < n := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩
  · exact h ▸ he.1
  · exact h ▸ he.2

theorem incident_right_lt {α : Type*} {n : Nat} {e : IndexedEdge α}
    (he : e.left < n ∧ e.right < n) {u v : Nat} (h : incident e u v) : v < n :=
  incident_left_lt he (incident_symm h)

private theorem adjacency_linked_iff {α : Type*} {n : Nat} {edges : List (IndexedEdge α)}
    (hin : ∀ e ∈ edges, e.left < n ∧ e.right < n) (u v : Nat) :
    v ∈ (adjacency n edges).getD u [] ↔ ∃ e ∈ edges, incident e u v := by
  constructor
  · exact incident_of_mem_adjacency edges
  · rintro ⟨e, he, hinc⟩
    exact (mem_adjacency_iff edges (incident_left_lt (hin e he) hinc)).mpr ⟨e, he, hinc⟩

/- **Component labels of an edge list.** If every endpoint is below `n`, the forest of the
stored adjacency of the list labels each vertex below `n` from `1` to `count`, uses every such
label, has at most `n` labels, and gives two vertices below `n` the same label exactly when they
are joined by a chain of edges of the list. Parallel edges, loops and isolated vertices are
allowed. -/
theorem forest_adjacency_labels {α : Type*} {n : Nat} {edges : List (IndexedEdge α)}
    (hin : ∀ e ∈ edges, e.left < n ∧ e.right < n) :
    (forest (adjacency n edges)).label.size = n ∧
      (∀ v < n, 0 < (forest (adjacency n edges)).label.getD v 0 ∧
        (forest (adjacency n edges)).label.getD v 0 ≤ (forest (adjacency n edges)).count) ∧
      (∀ c, 0 < c → c ≤ (forest (adjacency n edges)).count →
        ∃ v < n, (forest (adjacency n edges)).label.getD v 0 = c) ∧
      (forest (adjacency n edges)).count ≤ n ∧
      ∀ u v, u < n → ((forest (adjacency n edges)).label.getD u 0 =
          (forest (adjacency n edges)).label.getD v 0 ↔
        Relation.ReflTransGen (fun a b ↦ ∃ e ∈ edges, incident e a b) u v) := by
  have hsize := adjacency_size n edges
  have hrange (u v : Nat) (h : v ∈ (adjacency n edges).getD u []) :
      v < (adjacency n edges).size := by
    obtain ⟨e, he, hinc⟩ := incident_of_mem_adjacency edges h
    rw [hsize]
    exact incident_right_lt (hin e he) hinc
  have hsymm (u v : Nat) (h : v ∈ (adjacency n edges).getD u []) :
      u ∈ (adjacency n edges).getD v [] := by
    obtain ⟨e, he, hinc⟩ := incident_of_mem_adjacency edges h
    exact (adjacency_linked_iff hin v u).mpr ⟨e, he, incident_symm hinc⟩
  have hrel : (fun a b ↦ b ∈ (adjacency n edges).getD a []) =
      (fun a b ↦ ∃ e ∈ edges, incident e a b) := by
    funext a b
    exact propext (adjacency_linked_iff hin a b)
  obtain ⟨h1, h2, h3, h4⟩ := forest_labels hrange hsymm
  rw [hsize] at h1 h2 h3 h4
  rw [hrel] at h4
  refine ⟨h1, h2, h3, ?_, h4⟩
  have hsub : Finset.range (forest (adjacency n edges)).count ⊆
      (Finset.range n).image fun v ↦ (forest (adjacency n edges)).label.getD v 0 - 1 := by
    intro c hc
    obtain ⟨v, hv, hvc⟩ := h3 (c + 1) (Nat.succ_pos c) (Finset.mem_range.mp hc)
    exact Finset.mem_image.mpr ⟨v, Finset.mem_range.mpr hv, by rw [hvc, Nat.add_sub_cancel]⟩
  simpa using (Finset.card_le_card hsub).trans Finset.card_image_le

/-- `reduceRound` keeps the source component exactly when the low edges join the source to the
target. -/
private theorem reduceRound_keeps_iff {α : Type*} (g : SearchState α) (low : List (IndexedEdge α))
    (hin : ∀ e ∈ low, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) :
    ((forest (adjacency g.vertexCount low)).label.getD g.source 0 ==
        (forest (adjacency g.vertexCount low)).label.getD g.target 0) = true ↔
      Relation.ReflTransGen (fun a b ↦ ∃ e ∈ low, incident e a b) g.source g.target := by
  rw [beq_iff_eq]
  exact (forest_adjacency_labels hin).2.2.2.2 _ _ hs

/-- Vertices with the same contracted index lie in one low-edge component. -/
private theorem component_eq_iff {α : Type*} {n : Nat} {low : List (IndexedEdge α)}
    (hin : ∀ e ∈ low, e.left < n ∧ e.right < n) {u v : Nat} (hu : u < n) (hv : v < n) :
    (forest (adjacency n low)).label.getD u 0 - 1 = (forest (adjacency n low)).label.getD v 0 - 1 ↔
      Relation.ReflTransGen (fun a b ↦ ∃ e ∈ low, incident e a b) u v := by
  obtain ⟨_, hpos, _, _, heq⟩ := forest_adjacency_labels hin
  rw [← heq u v hu]
  have := (hpos u hu).1
  have := (hpos v hv).1
  constructor <;> intro h <;> omega

private theorem mem_contractComponents_edges {α : Type*} {g : SearchState α}
    {high : List (IndexedEdge α)} {f : Forest} {e' : IndexedEdge α} :
    e' ∈ (contractComponents g high f).edges ↔ ∃ e ∈ high,
      f.label.getD e.left 0 - 1 ≠ f.label.getD e.right 0 - 1 ∧
        e' = ⟨f.label.getD e.left 0 - 1, f.label.getD e.right 0 - 1, e.key⟩ := by
  unfold contractComponents
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩
    refine ⟨e, he, ?_⟩
    dsimp only at h
    by_cases hc : f.label.getD e.left 0 - 1 = f.label.getD e.right 0 - 1
    · rw [ite_eq_left (by rw [beq_iff_eq]; exact hc)] at h
      cases h
    · rw [ite_eq_right (by rw [beq_iff_eq]; exact hc)] at h
      exact ⟨hc, (Option.some.inj h).symm⟩
  · rintro ⟨e, he, hc, rfl⟩
    exact ⟨e, he, ite_eq_right (by rw [beq_iff_eq]; exact hc)⟩

/-- **Contraction keeps every threshold reachability.** Let the low edges join no path from the
source to the target. For every key bound `b` at least the pivot, the contracted state joins its
source and target with edges of key at most `b` exactly when the original edge list does. The
contracted state is valid: its endpoints and edge endpoints are below its vertex count. -/
private theorem contractComponents_reachable_iff {α : Type*} [LinearOrder α] (g : SearchState α)
    (pivot : α) (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) (ht : g.target < g.vertexCount) :
    let low := g.edges.filter (fun e ↦ decide (e.key ≤ pivot))
    let high := g.edges.filter (fun e ↦ decide (pivot < e.key))
    let child := contractComponents g high (forest (adjacency g.vertexCount low))
    (child.source < child.vertexCount ∧ child.target < child.vertexCount ∧
      ∀ e ∈ child.edges, e.left < child.vertexCount ∧ e.right < child.vertexCount) ∧
    ∀ b, pivot ≤ b → (Relation.ReflTransGen (JoinedAtMost child.edges b) child.source child.target ↔
      Relation.ReflTransGen (JoinedAtMost g.edges b) g.source g.target) := by
  intro low high child
  have hlow : ∀ e ∈ low, e.left < g.vertexCount ∧ e.right < g.vertexCount :=
    fun e he ↦ hin e (List.mem_filter.mp he).1
  have hhigh : ∀ e ∈ high, e.left < g.vertexCount ∧ e.right < g.vertexCount :=
    fun e he ↦ hin e (List.mem_filter.mp he).1
  obtain ⟨_, hpos, _, _, _⟩ := forest_adjacency_labels hlow
  let comp := fun u ↦ (forest (adjacency g.vertexCount low)).label.getD u 0 - 1
  have comp_lt (u : Nat) (hu : u < g.vertexCount) :
      comp u < (forest (adjacency g.vertexCount low)).count := by
    have := hpos u hu
    change (forest (adjacency g.vertexCount low)).label.getD u 0 - 1 <
      (forest (adjacency g.vertexCount low)).count
    omega
  refine ⟨⟨comp_lt _ hs, comp_lt _ ht, ?_⟩, ?_⟩
  · intro e' he'
    obtain ⟨e, he, _, rfl⟩ := mem_contractComponents_edges.mp he'
    exact ⟨comp_lt _ (hhigh e he).1, comp_lt _ (hhigh e he).2⟩
  intro b hb
  -- One step of the original graph at `b` either stays in a low component or crosses a
  -- surviving heavy edge.
  have step (u v : Nat) (h : JoinedAtMost g.edges b u v) :
      Relation.ReflTransGen (JoinedAtMost child.edges b) (comp u) (comp v) := by
    obtain ⟨e, he, hkey, hinc⟩ := h
    have hu := incident_left_lt (hin e he) hinc
    have hv := incident_right_lt (hin e he) hinc
    by_cases hp : e.key ≤ pivot
    · have hc : comp u = comp v := (component_eq_iff hlow hu hv).mpr
        (.single ⟨e, List.mem_filter.mpr ⟨he, by simpa using hp⟩, hinc⟩)
      rw [hc]
    · by_cases hc : comp u = comp v
      · rw [hc]
      · have heh : e ∈ high := List.mem_filter.mpr ⟨he, by simpa using lt_of_not_ge hp⟩
        refine .single ⟨⟨comp e.left, comp e.right, e.key⟩, ?_, hkey, ?_⟩
        · refine mem_contractComponents_edges.mpr ⟨e, heh, ?_, rfl⟩
          rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; exact hc
          · rw [h1, h2]; exact Ne.symm hc
        · rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨congrArg comp h1, congrArg comp h2⟩
          · exact Or.inr ⟨congrArg comp h1, congrArg comp h2⟩
  -- A low-edge chain is a chain at `b`.
  have lowLift {u v : Nat} (h : Relation.ReflTransGen (fun a b ↦ ∃ e ∈ low, incident e a b) u v) :
      Relation.ReflTransGen (JoinedAtMost g.edges b) u v := by
    refine Relation.ReflTransGen.mono ?_ _ _ h
    rintro x y ⟨e, he, hinc⟩
    obtain ⟨he, hp⟩ := List.mem_filter.mp he
    exact ⟨e, he, (of_decide_eq_true hp).trans hb, hinc⟩
  constructor
  · intro h
    -- Lift a contracted chain to the original vertices, generalizing its endpoints.
    have lift : ∀ X Y, Relation.ReflTransGen (JoinedAtMost child.edges b) X Y →
        ∀ x y, x < g.vertexCount → y < g.vertexCount → comp x = X → comp y = Y →
          Relation.ReflTransGen (JoinedAtMost g.edges b) x y := by
      intro X Y hXY
      induction hXY with
      | refl =>
        intro x y hx hy hxX hyX
        exact lowLift ((component_eq_iff hlow hx hy).mp (hxX.trans hyX.symm))
      | @tail Z W _ hZW ih =>
        intro x y hx hy hxX hyW
        obtain ⟨e', he', hkey, hinc⟩ := hZW
        obtain ⟨e, he, _, rfl⟩ := mem_contractComponents_edges.mp he'
        have heg := (List.mem_filter.mp he).1
        have hl := (hhigh e he).1
        have hr := (hhigh e he).2
        have hedge : JoinedAtMost g.edges b e.left e.right :=
          ⟨e, heg, hkey, Or.inl ⟨rfl, rfl⟩⟩
        rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ((ih x e.left hx hl hxX h1).tail hedge).trans
            (lowLift ((component_eq_iff hlow hr hy).mp (h2.trans hyW.symm)))
        · exact ((ih x e.right hx hr hxX h1).tail ⟨e, heg, hkey, Or.inr ⟨rfl, rfl⟩⟩).trans
            (lowLift ((component_eq_iff hlow hl hy).mp (h2.trans hyW.symm)))
    exact lift _ _ h _ _ hs ht rfl rfl
  · intro h
    have proj : ∀ x y, Relation.ReflTransGen (JoinedAtMost g.edges b) x y →
        Relation.ReflTransGen (JoinedAtMost child.edges b) (comp x) (comp y) := by
      intro x y hxy
      induction hxy with
      | refl => exact .refl
      | tail _ hcd ih => exact ih.trans (step _ _ hcd)
    exact proj _ _ h

end Cslib.Algorithms.Lean.BottleneckSearch

/-! ### Both branches of `reduceRound` keep every threshold

Together with the label theorem, the results below show that one round of the executable
reducer, on the two pivot filters it is called with in `search`, returns a valid state whose
source and target are joined by edges of key at most `b` exactly when they are in the input,
for every `b`. The keep branch uses the injective compact numbering computed by `compact`.
-/

namespace Cslib.Algorithms.Lean.BottleneckSearch

private theorem lowRel_eq {α : Type*} [LinearOrder α] (edges : List (IndexedEdge α)) (pivot : α) :
    (fun a b ↦ ∃ e ∈ edges.filter (fun e ↦ decide (e.key ≤ pivot)), incident e a b) =
      JoinedAtMost edges pivot := by
  funext a b
  apply propext
  constructor
  · rintro ⟨e, he, hinc⟩
    obtain ⟨he, hp⟩ := List.mem_filter.mp he
    exact ⟨e, he, of_decide_eq_true hp, hinc⟩
  · rintro ⟨e, he, hp, hinc⟩
    exact ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true hp⟩, hinc⟩

theorem joinedAtMost_mono {α : Type*} [LinearOrder α] {edges : List (IndexedEdge α)}
    {a b : α} (hab : a ≤ b) {u v : Nat} (h : Relation.ReflTransGen (JoinedAtMost edges a) u v) :
    Relation.ReflTransGen (JoinedAtMost edges b) u v :=
  Relation.ReflTransGen.mono (fun _ _ ⟨e, he, hk, hinc⟩ ↦ ⟨e, he, hk.trans hab, hinc⟩) _ _ h

private theorem reduceRound_contract {α : Type*} [LinearOrder α] (g : SearchState α) (pivot : α)
    (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount)
    (hsep : ¬Relation.ReflTransGen (JoinedAtMost g.edges pivot) g.source g.target) :
    reduceRound g (g.edges.filter (fun e ↦ decide (e.key ≤ pivot)))
        (g.edges.filter (fun e ↦ decide (pivot < e.key))) =
      contractComponents g (g.edges.filter (fun e ↦ decide (pivot < e.key)))
        (forest (adjacency g.vertexCount (g.edges.filter (fun e ↦ decide (e.key ≤ pivot))))) := by
  have hlow : ∀ e ∈ g.edges.filter (fun e ↦ decide (e.key ≤ pivot)),
      e.left < g.vertexCount ∧ e.right < g.vertexCount :=
    fun e he ↦ hin e (List.mem_filter.mp he).1
  unfold reduceRound
  dsimp only
  refine ite_eq_right fun h ↦ hsep ?_
  rw [← lowRel_eq]
  exact (reduceRound_keeps_iff g _ hlow hs).mp h

/-- **The contraction branch keeps every threshold.** If edges of key at most the pivot do not
join the source to the target, `reduceRound` on the two pivot filters returns a valid contracted
state with distinct endpoints, joined by edges of key at most `b` exactly when the source and target
are joined in the input, for every `b`. -/
private theorem reduceRound_contract_reachable_iff {α : Type*} [LinearOrder α] (g : SearchState α)
    (pivot : α) (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) (ht : g.target < g.vertexCount)
    (hsep : ¬Relation.ReflTransGen (JoinedAtMost g.edges pivot) g.source g.target) :
    let child := reduceRound g (g.edges.filter (fun e ↦ decide (e.key ≤ pivot)))
      (g.edges.filter (fun e ↦ decide (pivot < e.key)))
    (child.source < child.vertexCount ∧ child.target < child.vertexCount ∧
      (∀ e ∈ child.edges, e.left < child.vertexCount ∧ e.right < child.vertexCount) ∧
      child.source ≠ child.target) ∧
    ∀ b, Relation.ReflTransGen (JoinedAtMost child.edges b) child.source child.target ↔
      Relation.ReflTransGen (JoinedAtMost g.edges b) g.source g.target := by
  intro child
  unfold child
  rw [reduceRound_contract g pivot hin hs hsep]
  have hlow : ∀ e ∈ g.edges.filter (fun e ↦ decide (e.key ≤ pivot)),
      e.left < g.vertexCount ∧ e.right < g.vertexCount :=
    fun e he ↦ hin e (List.mem_filter.mp he).1
  have hsep' : ¬Relation.ReflTransGen
      (fun a b ↦ ∃ e ∈ g.edges.filter (fun e ↦ decide (e.key ≤ pivot)), incident e a b)
      g.source g.target := by
    rw [lowRel_eq]; exact hsep
  obtain ⟨⟨hcs, hct, hce⟩, hge⟩ := contractComponents_reachable_iff g pivot hin hs ht
  have hne : (contractComponents g (g.edges.filter (fun e ↦ decide (pivot < e.key)))
        (forest (adjacency g.vertexCount
          (g.edges.filter (fun e ↦ decide (e.key ≤ pivot)))))).source ≠
      (contractComponents g (g.edges.filter (fun e ↦ decide (pivot < e.key)))
        (forest (adjacency g.vertexCount
          (g.edges.filter (fun e ↦ decide (e.key ≤ pivot)))))).target :=
    fun h ↦ hsep' ((component_eq_iff hlow hs ht).mp h)
  refine ⟨⟨hcs, hct, hce, hne⟩, fun b ↦ ?_⟩
  rcases le_or_gt pivot b with hb | hb
  · exact hge b hb
  · constructor
    · intro h
      rcases Relation.ReflTransGen.cases_tail h with h | ⟨_, _, e', he', hkey, _⟩
      · exact absurd h.symm hne
      · obtain ⟨e, he, _, rfl⟩ := mem_contractComponents_edges.mp he'
        have hp := of_decide_eq_true (List.mem_filter.mp he).2
        exact absurd (lt_of_le_of_lt hkey (hb.trans hp)) (lt_irrefl _)
    · intro h
      exact absurd (joinedAtMost_mono hb.le h) hsep

/- One iteration of the loop of `compact`. -/
@[expose] def compactStep (labels : Array Nat) (color : Nat) (st : Nat × Array (Option Nat))
    (v : Nat) : Nat × Array (Option Nat) :=
  if labels.getD v 0 == color then (st.1 + 1, st.2.set! v (some st.1)) else (st.1, st.2)

theorem compact_eq_foldl (labels : Array Nat) (color : Nat) :
    compact labels color = (List.range' 0 labels.size).foldl (compactStep labels color)
      (0, Array.replicate labels.size none) := by
  unfold compact
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  generalize List.range' 0 labels.size = l
  generalize ((0 : Nat), (Array.replicate labels.size none : Array (Option Nat))) = init
  induction l generalizing init with
  | nil => rfl
  | cons v l ih =>
    simp only [List.forIn_cons, List.foldl_cons]
    unfold compactStep
    split <;> exact ih _

/- Invariant of `compact` after the vertices below `k`: exactly the vertices of the chosen
colour receive distinct indices, and these indices are all the values below the counter. -/
structure CompactInv (labels : Array Nat) (color k : Nat)
    (st : Nat × Array (Option Nat)) : Prop where
  size : st.2.size = labels.size
  mem : ∀ v, (∃ i, st.2.getD v none = some i) ↔ v < k ∧ labels.getD v 0 = color
  lt : ∀ v i, st.2.getD v none = some i → i < st.1
  inj : ∀ v w i, st.2.getD v none = some i → st.2.getD w none = some i → v = w
  onto : ∀ i < st.1, ∃ v, st.2.getD v none = some i

private theorem getD_replicate_none (n v : Nat) :
    (Array.replicate n (none : Option Nat)).getD v none = none := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

/- `compact` numbers the vertices of one colour injectively and onto an initial segment. -/
theorem compact_spec (labels : Array Nat) (color : Nat) :
    CompactInv labels color labels.size (compact labels color) := by
  rw [compact_eq_foldl]
  suffices h : ∀ k ≤ labels.size, CompactInv labels color k
      ((List.range' 0 k).foldl (compactStep labels color)
        (0, Array.replicate labels.size none)) from
    h _ (Nat.le_refl _)
  intro k hk
  induction k with
  | zero =>
    refine ⟨Array.size_replicate .., fun v ↦ ?_, fun v i h ↦ ?_, fun v w i h _ ↦ ?_,
      fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    · change (∃ i, (Array.replicate labels.size none).getD v none = some i) ↔ _
      rw [getD_replicate_none]
      constructor
      · rintro ⟨_, h⟩; cases h
      · rintro ⟨h, _⟩; exact absurd h (Nat.not_lt_zero _)
    · change (Array.replicate labels.size none).getD v none = some i at h
      rw [getD_replicate_none] at h; cases h
    · change (Array.replicate labels.size none).getD v none = some i at h
      rw [getD_replicate_none] at h; cases h
  | succ k ih =>
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.zero_add,
      Nat.one_mul]
    have hk' : k < labels.size := hk
    have spec := ih (Nat.le_of_succ_le hk)
    generalize (List.range' 0 k).foldl (compactStep labels color)
      (0, Array.replicate labels.size none) = st at spec ⊢
    obtain ⟨next, remap⟩ := st
    obtain ⟨hsize, hmem, hlt, hinj, honto⟩ := spec
    dsimp only at hsize hmem hlt hinj honto
    have hk_none (i : Nat) : remap.getD k none ≠ some i := fun h ↦ by
      have := (hmem k).mp ⟨i, h⟩
      omega
    unfold compactStep
    dsimp only
    by_cases hc : labels.getD k 0 = color
    · rw [ite_eq_left (by rw [beq_iff_eq]; exact hc)]
      have hks : k < remap.size := hsize ▸ hk'
      have hget (w : Nat) : (remap.set! k (some next)).getD w none =
          if k = w then some next else remap.getD w none := by
        rw [getD_set!]
        by_cases hw : k = w
        · rw [ite_eq_left ⟨hw, hks⟩, ite_eq_left hw]
        · rw [ite_eq_right (fun h ↦ hw h.1), ite_eq_right hw]
      refine ⟨(Array.size_set! _ _ _).trans hsize, fun w ↦ ?_, fun w i h ↦ ?_,
        fun v w i hv hw ↦ ?_, fun i hi ↦ ?_⟩
      · dsimp only
        rw [hget]
        by_cases hw : k = w
        · subst hw
          rw [ite_eq_left rfl]
          exact ⟨fun _ ↦ ⟨Nat.lt_succ_self _, hc⟩, fun _ ↦ ⟨next, rfl⟩⟩
        · rw [ite_eq_right hw, hmem w]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨Nat.lt_succ_of_lt h1, h2⟩
          · rintro ⟨h1, h2⟩
            refine ⟨?_, h2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h1 | h1
            · exact h1
            · exact absurd h1.symm hw
      · dsimp only at h ⊢
        rw [hget] at h
        by_cases hw : k = w
        · rw [ite_eq_left hw] at h; cases h; exact Nat.lt_succ_self _
        · rw [ite_eq_right hw] at h; exact Nat.lt_succ_of_lt (hlt w i h)
      · dsimp only at hv hw
        rw [hget] at hv hw
        by_cases hkv : k = v <;> by_cases hkw : k = w
        · exact hkv.symm.trans hkw
        · rw [ite_eq_left hkv] at hv; rw [ite_eq_right hkw] at hw; cases hv
          exact absurd (hlt w _ hw) (Nat.lt_irrefl _)
        · rw [ite_eq_right hkv] at hv; rw [ite_eq_left hkw] at hw; cases hw
          exact absurd (hlt v _ hv) (Nat.lt_irrefl _)
        · rw [ite_eq_right hkv] at hv; rw [ite_eq_right hkw] at hw; exact hinj v w i hv hw
      · dsimp only at hi ⊢
        by_cases hin : i = next
        · exact ⟨k, by rw [hget, ite_eq_left rfl, hin]⟩
        · obtain ⟨v, hv⟩ := honto i (by omega)
          refine ⟨v, ?_⟩
          rw [hget, ite_eq_right ?_]
          · exact hv
          · rintro rfl; exact hk_none i hv
    · rw [ite_eq_right (by rw [beq_iff_eq]; exact hc)]
      refine ⟨hsize, fun w ↦ ?_, hlt, hinj, honto⟩
      dsimp only
      rw [hmem w]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Nat.lt_succ_of_lt h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h1 | rfl
        · exact h1
        · exact absurd h2 hc

/- **The keep branch keeps every threshold.** If edges of key at most the pivot join the source
to the target, the component kept from the pivot's lower filter is a valid state with distinct
endpoints when the input has them, joined by edges of key at most `b` exactly when the source
and target are joined in the input, for every `b`. -/
theorem keepComponent_reachable_iff {α : Type*} [LinearOrder α] (g : SearchState α)
    (pivot : α) (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount)
    (hconn : Relation.ReflTransGen (JoinedAtMost g.edges pivot) g.source g.target) :
    let low := g.edges.filter (fun e ↦ decide (e.key ≤ pivot))
    let child := keepComponent g low (forest (adjacency g.vertexCount low)).label
    (child.source < child.vertexCount ∧ child.target < child.vertexCount ∧
      (∀ e ∈ child.edges, e.left < child.vertexCount ∧ e.right < child.vertexCount) ∧
      (g.source ≠ g.target → child.source ≠ child.target)) ∧
    ∀ b, Relation.ReflTransGen (JoinedAtMost child.edges b) child.source child.target ↔
      Relation.ReflTransGen (JoinedAtMost g.edges b) g.source g.target := by
  intro low child
  have hlow : ∀ e ∈ low, e.left < g.vertexCount ∧ e.right < g.vertexCount :=
    fun e he ↦ hin e (List.mem_filter.mp he).1
  obtain ⟨hlsize, _, _, _, heq⟩ := forest_adjacency_labels hlow
  have hconn' : Relation.ReflTransGen (fun a b ↦ ∃ e ∈ low, incident e a b) g.source g.target := by
    rw [lowRel_eq]; exact hconn
  have ht : g.target < g.vertexCount := by
    rcases Relation.ReflTransGen.cases_tail hconn' with h | ⟨_, _, e, he, hinc⟩
    · exact h ▸ hs
    · exact incident_right_lt (hlow e he) hinc
  have hst := (heq g.source g.target hs).mpr hconn'
  have hspec := compact_spec (forest (adjacency g.vertexCount low)).label
    ((forest (adjacency g.vertexCount low)).label.getD g.source 0)
  unfold child keepComponent
  generalize compact (forest (adjacency g.vertexCount low)).label
    ((forest (adjacency g.vertexCount low)).label.getD g.source 0) = st at hspec ⊢
  obtain ⟨k, remap⟩ := st
  obtain ⟨hsize, hmem, hlt, hinj, _⟩ := hspec
  dsimp only at hsize hmem hlt hinj ⊢
  rw [hlsize] at hmem
  obtain ⟨is, his⟩ := (hmem g.source).mpr ⟨hs, rfl⟩
  obtain ⟨it, hit⟩ := (hmem g.target).mpr ⟨ht, hst.symm⟩
  rw [his, hit, Option.getD_some, Option.getD_some]
  have mem_edges (e' : IndexedEdge α) : e' ∈ low.filterMap (fun e ↦
        match remap.getD e.left none, remap.getD e.right none with
        | some u, some v => some ⟨u, v, e.key⟩
        | _, _ => none) ↔
      ∃ e ∈ low, ∃ u v, remap.getD e.left none = some u ∧ remap.getD e.right none = some v ∧
        e' = ⟨u, v, e.key⟩ := by
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨e, he, h⟩
      split at h
      · rename_i u v hl hr
        exact ⟨e, he, u, v, hl, hr, (Option.some.inj h).symm⟩
      · cases h
    · rintro ⟨e, he, u, v, hl, hr, rfl⟩
      refine ⟨e, he, ?_⟩
      rw [hl, hr]
  refine ⟨⟨hlt _ _ his, hlt _ _ hit, fun e' he' ↦ ?_, fun hne heq' ↦ ?_⟩, fun b ↦ ?_⟩
  · obtain ⟨e, _, u, v, hl, hr, rfl⟩ := (mem_edges e').mp he'
    exact ⟨hlt _ _ hl, hlt _ _ hr⟩
  · exact hne (hinj _ _ _ his (heq' ▸ hit))
  -- Lift a kept chain back through the injective numbering.
  have lift : ∀ X Y, Relation.ReflTransGen (JoinedAtMost (low.filterMap (fun e ↦
        match remap.getD e.left none, remap.getD e.right none with
        | some u, some v => some ⟨u, v, e.key⟩
        | _, _ => none)) b) X Y →
      ∀ x y, remap.getD x none = some X → remap.getD y none = some Y →
        Relation.ReflTransGen (JoinedAtMost low b) x y := by
    intro X Y h
    induction h with
    | refl =>
      intro x y hx hy
      rw [hinj x y _ hx hy]
    | @tail Z W _ hZW ih =>
      intro x y hx hy
      obtain ⟨e', he', hkey, hinc⟩ := hZW
      obtain ⟨e, he, u, v, hl, hr, rfl⟩ := (mem_edges e').mp he'
      rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · dsimp only at h1 h2 hkey
        subst h1 h2
        exact (ih x e.left hx hl).tail ⟨e, he, hkey, Or.inl ⟨rfl, hinj _ _ _ hr hy⟩⟩
      · dsimp only at h1 h2 hkey
        subst h1 h2
        exact (ih x e.right hx hr).tail ⟨e, he, hkey, Or.inr ⟨rfl, hinj _ _ _ hl hy⟩⟩
  -- Project a chain of the kept edges, which never leaves the source component.
  have proj : ∀ x y, Relation.ReflTransGen (JoinedAtMost low b) x y →
      ∀ X, remap.getD x none = some X → ∃ Y, remap.getD y none = some Y ∧
        Relation.ReflTransGen (JoinedAtMost (low.filterMap (fun e ↦
          match remap.getD e.left none, remap.getD e.right none with
          | some u, some v => some ⟨u, v, e.key⟩
          | _, _ => none)) b) X Y := by
    intro x y h
    induction h with
    | refl => exact fun X hX ↦ ⟨X, hX, .refl⟩
    | @tail z w _ hzw ih =>
      intro X hX
      obtain ⟨Z, hZ, hXZ⟩ := ih X hX
      obtain ⟨e, he, hkey, hinc⟩ := hzw
      obtain ⟨hz, hzc⟩ := (hmem z).mp ⟨Z, hZ⟩
      have hw := incident_right_lt (hlow e he) hinc
      have hzw : (forest (adjacency g.vertexCount low)).label.getD z 0 =
          (forest (adjacency g.vertexCount low)).label.getD w 0 :=
        (heq z w hz).mpr (.single ⟨e, he, hinc⟩)
      obtain ⟨W, hW⟩ := (hmem w).mpr ⟨hw, hzw ▸ hzc⟩
      refine ⟨W, hW, hXZ.tail ?_⟩
      rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨⟨Z, W, e.key⟩, (mem_edges _).mpr ⟨e, he, Z, W, h1 ▸ hZ, h2 ▸ hW, rfl⟩, hkey,
          Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨W, Z, e.key⟩, (mem_edges _).mpr ⟨e, he, W, Z, h2 ▸ hW, h1 ▸ hZ, rfl⟩, hkey,
          Or.inr ⟨rfl, rfl⟩⟩
  have hkept : Relation.ReflTransGen (JoinedAtMost (low.filterMap (fun e ↦
        match remap.getD e.left none, remap.getD e.right none with
        | some u, some v => some ⟨u, v, e.key⟩
        | _, _ => none)) b) is it ↔
      Relation.ReflTransGen (JoinedAtMost low b) g.source g.target := by
    constructor
    · exact fun h ↦ lift _ _ h _ _ his hit
    · intro h
      obtain ⟨Y, hY, h⟩ := proj _ _ h _ his
      rw [hit] at hY
      cases hY
      exact h
  refine hkept.trans ?_
  rcases le_or_gt pivot b with hb | hb
  · constructor
    · exact fun _ ↦ joinedAtMost_mono hb hconn
    · intro _
      refine Relation.ReflTransGen.mono ?_ _ _ hconn'
      rintro x y ⟨e, he, hinc⟩
      exact ⟨e, he, (of_decide_eq_true (List.mem_filter.mp he).2).trans hb, hinc⟩
  · constructor
    · refine Relation.ReflTransGen.mono ?_ _ _
      rintro x y ⟨e, he, hkey, hinc⟩
      exact ⟨e, (List.mem_filter.mp he).1, hkey, hinc⟩
    · refine Relation.ReflTransGen.mono ?_ _ _
      rintro x y ⟨e, he, hkey, hinc⟩
      exact ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true (hkey.trans hb.le)⟩, hkey, hinc⟩

/- **One round of the executable reducer keeps every threshold.** For an input whose source,
target and edge endpoints are below its vertex count, `reduceRound` on the two pivot filters
used by `search` returns a state with the same properties, with distinct endpoints when the
input has them, whose source and target are joined by edges of key at most `b` exactly when the
input's are, for every key bound `b`. -/
theorem reduceRound_reachable_iff {α : Type*} [LinearOrder α] (g : SearchState α)
    (pivot : α) (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) (ht : g.target < g.vertexCount) :
    let child := reduceRound g (g.edges.filter (fun e ↦ decide (e.key ≤ pivot)))
      (g.edges.filter (fun e ↦ decide (pivot < e.key)))
    (child.source < child.vertexCount ∧ child.target < child.vertexCount ∧
      (∀ e ∈ child.edges, e.left < child.vertexCount ∧ e.right < child.vertexCount) ∧
      (g.source ≠ g.target → child.source ≠ child.target)) ∧
    ∀ b, Relation.ReflTransGen (JoinedAtMost child.edges b) child.source child.target ↔
      Relation.ReflTransGen (JoinedAtMost g.edges b) g.source g.target := by
  intro child
  by_cases hconn : Relation.ReflTransGen (JoinedAtMost g.edges pivot) g.source g.target
  · have hlow : ∀ e ∈ g.edges.filter (fun e ↦ decide (e.key ≤ pivot)),
        e.left < g.vertexCount ∧ e.right < g.vertexCount :=
      fun e he ↦ hin e (List.mem_filter.mp he).1
    have hkeep : child = keepComponent g (g.edges.filter (fun e ↦ decide (e.key ≤ pivot)))
        (forest (adjacency g.vertexCount
          (g.edges.filter (fun e ↦ decide (e.key ≤ pivot))))).label := by
      unfold child reduceRound
      dsimp only
      refine ite_eq_left ?_
      rw [reduceRound_keeps_iff g _ hlow hs, lowRel_eq]
      exact hconn
    rw [hkeep]
    exact keepComponent_reachable_iff g pivot hin hs hconn
  · obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := reduceRound_contract_reachable_iff g pivot hin hs ht hconn
    exact ⟨⟨h1, h2, h3, fun _ ↦ h4⟩, h5⟩

end Cslib.Algorithms.Lean.BottleneckSearch

/-! ### The selected cutoff is least

When the source, target and edge endpoints are in range and the source and target differ,
any key returned by `search` is the least joining threshold. The result for a returned key
does not require distinct keys or a guarantee that the shrink guard succeeds: the reductions
preserve threshold reachability whenever search continues.
-/

namespace Cslib.Algorithms.Lean.BottleneckSearch

theorem single_edge_bound {α : Type*} [LinearOrder α] {e : IndexedEdge α} {s t : Nat}
    (hne : s ≠ t) {b : α} (hb : Relation.ReflTransGen (JoinedAtMost [e] b) s t) : e.key ≤ b := by
  rcases Relation.ReflTransGen.cases_tail hb with h | ⟨_, _, e', he', hkey, _⟩
  · exact absurd h.symm hne
  · rw [List.mem_singleton] at he'
    exact he' ▸ hkey

/- **`search` returns the least threshold.** On a state whose source, target and edge endpoints
are below its vertex count and whose endpoints differ, a key returned by `search` admits a chain
from the source to the target through edges of key at most that key, and every key bound
admitting such a chain is at least that key. -/
theorem search_sound {α : Type*} [LinearOrder α] (fuel : Nat) : ∀ g : SearchState α,
    (∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount) →
    g.source < g.vertexCount → g.target < g.vertexCount → g.source ≠ g.target →
    ∀ x, (search fuel g).ret = some x →
      Relation.ReflTransGen (JoinedAtMost g.edges x) g.source g.target ∧
        ∀ b, Relation.ReflTransGen (JoinedAtMost g.edges b) g.source g.target → x ≤ b := by
  induction fuel with
  | zero =>
    intro g _ _ _ _ x h
    simp [search] at h
  | succ fuel ih =>
    intro g hin hs ht hne x h
    cases hedges : g.edges with
    | nil => simp [search, hedges] at h
    | cons e rest =>
      cases rest with
      | nil =>
        simp only [search, hedges, TimeM.ret_pure] at h
        split at h
        · rename_i hc
          obtain rfl := Option.some.inj h
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
          exact ⟨.single ⟨e, List.mem_singleton_self e, le_rfl, hc⟩,
            fun b hb ↦ single_edge_bound hne hb⟩
        · cases h
      | cons e₂ rest =>
        simp only [search, hedges, TimeM.ret_bind] at h
        split at h
        · simp at h
        · rename_i pivot _
          simp only [filterComparisons, TimeM.ret_bind] at h
          rw [← hedges] at h ⊢
          split at h
          · obtain ⟨⟨hcs, hct, hce, hcne⟩, hreach⟩ := reduceRound_reachable_iff g pivot hin hs ht
            obtain ⟨hx, hmin⟩ := ih _ hce hcs hct (hcne hne) x h
            exact ⟨(hreach x).mp hx, fun b hb ↦ hmin b ((hreach b).mpr hb)⟩
          · simp at h

theorem single_edge_joins {α : Type*} [LinearOrder α] {e : IndexedEdge α} {s t : Nat}
    {b : α} (h : Relation.ReflTransGen (JoinedAtMost [e] b) s t) (hne : s ≠ t) :
    incident e s t := by
  have key : ∀ y, Relation.ReflTransGen (JoinedAtMost [e] b) s y → y = s ∨ incident e s y := by
    intro y hy
    induction hy with
    | refl => exact Or.inl rfl
    | tail _ hyz ih =>
      obtain ⟨e', he', _, hinc⟩ := hyz
      rw [List.mem_singleton] at he'
      subst he'
      rcases ih with rfl | hsy
      · exact Or.inr hinc
      · left
        rcases hsy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hinc with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  rcases key t h with h | h
  · exact absurd h.symm hne
  · exact h

/- **`search` answers whenever the endpoints are joined.** On a state whose source, target and
edge endpoints are below its vertex count, whose endpoints differ, whose keys are distinct and
whose edge count is below the fuel, `search` returns a key if some key bound admits a chain from
the source to the target. -/
theorem search_complete {α : Type*} [LinearOrder α] (fuel : Nat) : ∀ g : SearchState α,
    (∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount) →
    g.source < g.vertexCount → g.target < g.vertexCount → g.source ≠ g.target →
    (g.edges.map IndexedEdge.key).Nodup → g.edges.length < fuel →
    ∀ b, Relation.ReflTransGen (JoinedAtMost g.edges b) g.source g.target →
      ∃ x, (search fuel g).ret = some x := by
  induction fuel with
  | zero => intro g _ _ _ _ _ hlen; exact absurd hlen (Nat.not_lt_zero _)
  | succ fuel ih =>
    intro g hin hs ht hne hd hlen b hb
    cases hedges : g.edges with
    | nil =>
      rw [hedges] at hb
      rcases Relation.ReflTransGen.cases_tail hb with h | ⟨_, _, e', he', _⟩
      · exact absurd h.symm hne
      · cases he'
    | cons e rest =>
      cases rest with
      | nil =>
        rw [hedges] at hb
        have hinc := single_edge_joins hb hne
        refine ⟨e.key, ?_⟩
        simp only [search, hedges, TimeM.ret_pure]
        refine ite_eq_left ?_
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        exact hinc
      | cons e₂ rest =>
        have hm : 2 ≤ g.edges.length := by rw [hedges]; simp
        obtain ⟨pivot, hp⟩ := TimeM.medianOfMedians_exists (g.edges.map IndexedEdge.key)
          ((g.edges.length - 1) / 2) (by rw [List.length_map]; omega)
        obtain ⟨hshrink, hdchild⟩ := reduceRound_shrinks g hm hd pivot hp
        obtain ⟨⟨hcs, hct, hce, hcne⟩, hreach⟩ := reduceRound_reachable_iff g pivot hin hs ht
        obtain ⟨x, hx⟩ := ih _ hce hcs hct (hcne hne) hdchild (by omega) b ((hreach b).mpr hb)
        refine ⟨x, ?_⟩
        simp only [search, hedges, TimeM.ret_bind]
        rw [← hedges, List.length_map, hp]
        simp only [filterComparisons, TimeM.ret_bind]
        rw [ite_eq_left hshrink]
        exact hx

/- **Returned cutoffs are least.** If the counted executable search returns a cutoff and a
vertex list, the list is a source-to-target chain through edges of key at most the cutoff, the
cutoff admits a chain, and every key bound that admits a chain from the source to the target is
at least the cutoff. -/
theorem bottleneckPathCounted_sound {α : Type*} [LinearOrder α] (g : SearchState α)
    {cutoff : α} {path : List Nat} (h : (bottleneckPathCounted g).ret = some (cutoff, path)) :
    path.head? = some g.source ∧ path.getLast? = some g.target ∧
      path.IsChain (fun u v ↦ ∃ e ∈ g.edges, e.key ≤ cutoff ∧ incident e u v) ∧
      Relation.ReflTransGen (JoinedAtMost g.edges cutoff) g.source g.target ∧
      ∀ b, Relation.ReflTransGen (JoinedAtMost g.edges b) g.source g.target → cutoff ≤ b := by
  obtain ⟨h1, h2, h3⟩ := bottleneckPathCounted_path_sound g h
  refine ⟨h1, h2, h3, ?_⟩
  unfold bottleneckPathCounted at h
  split at h
  · simp at h
  · rename_i hc
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true, not_or,
      not_exists, not_and, not_le] at hc
    obtain ⟨⟨⟨hne, hs⟩, ht⟩, hin⟩ := hc
    rw [TimeM.ret_bind] at h
    split at h
    · simp at h
    · rename_i x hx
      simp only [TimeM.ret_bind, filterComparisons, TimeM.ret_pure] at h
      split at h
      · contradiction
      · cases h
        exact search_sound _ g hin hs ht hne _ hx

end Cslib.Algorithms.Lean.BottleneckSearch

/-! ### The final traversal recovers a path

During one exploration every labelled vertex has a predecessor chain to the start through
labelled vertices, of length at most the number of labelled vertices. Setting the predecessor
of a newly labelled vertex never changes such a chain, which only visits labelled vertices.
-/

namespace Cslib.Algorithms.Lean.BottleneckSearch

/-- Following stored predecessors from `w` through labelled vertices reaches `s` within `k`
steps of `recover`. -/
private def GoodChain (parents label : Array Nat) (s : Nat) : Nat → Nat → Prop
  | 0, _ => False
  | k + 1, w => label.getD w 0 ≠ 0 ∧ (w = s ∨ (parents.getD w parents.size < parents.size ∧
      GoodChain parents label s k (parents.getD w parents.size)))

private theorem goodChain_succ {parents label : Array Nat} {s : Nat} :
    ∀ {k w : Nat}, GoodChain parents label s k w → GoodChain parents label s (k + 1) w
  | 0, _, h => h.elim
  | _ + 1, _, ⟨hw, h⟩ => ⟨hw, h.imp_right fun ⟨hp, hc⟩ ↦ ⟨hp, goodChain_succ hc⟩⟩

private theorem goodChain_mono {parents label : Array Nat} {s k k' w : Nat} (hk : k ≤ k')
    (h : GoodChain parents label s k w) : GoodChain parents label s k' w := by
  induction hk with
  | refl => exact h
  | step _ ih => exact goodChain_succ ih

private theorem goodChain_set {parents label : Array Nat} {s v u c : Nat}
    (hv : label.getD v 0 = 0) : ∀ {k w : Nat}, GoodChain parents label s k w →
      GoodChain (parents.set! v u) (label.set! v c) s k w
  | 0, _, h => h.elim
  | k + 1, w, ⟨hw, h⟩ => by
    have hwv : v ≠ w := fun h ↦ hw (h ▸ hv)
    have hpar : (parents.set! v u).getD w (parents.set! v u).size =
        parents.getD w parents.size := by
      rw [Array.size_set!, getD_set!, ite_eq_right (fun h ↦ hwv h.1)]
    refine ⟨?_, ?_⟩
    · rw [getD_set!, ite_eq_right (fun h ↦ hwv h.1)]; exact hw
    · rcases h with h | ⟨hp, hc⟩
      · exact Or.inl h
      · right
        rw [hpar, Array.size_set!]
        exact ⟨hp, goodChain_set hv hc⟩

private theorem recover_of_goodChain {parents label : Array Nat} {s : Nat} :
    ∀ {k w : Nat} (acc : List Nat), GoodChain parents label s k w →
      ∃ path, recover parents s k w acc = some path
  | 0, _, _, h => h.elim
  | k + 1, w, acc, ⟨_, h⟩ => by
    simp only [recover]
    split
    · exact ⟨_, rfl⟩
    · rename_i hws
      have hws' : w ≠ s := fun h ↦ hws (by rw [beq_iff_eq]; exact h)
      obtain ⟨hp, hc⟩ := h.resolve_left hws'
      rw [ite_eq_left hp]
      exact recover_of_goodChain (w :: acc) hc

/-- Predecessor chains of all labelled vertices, bounded by the number of labelled vertices. -/
private structure ChainInv (n s : Nat) (f : Forest) : Prop where
  label_size : f.label.size = n
  parent_size : f.parent.size = n
  chain : ∀ w, f.label.getD w 0 ≠ 0 →
    GoodChain f.parent f.label s (n - unlabeledCount f.label) w

private theorem fold_discover_chain {n s c u : Nat} (hc : c ≠ 0) (ns todo : List Nat)
    (f : Forest) (hns : ∀ v ∈ ns, v < n) (hu : f.label.getD u 0 ≠ 0) (hinv : ChainInv n s f) :
    ChainInv n s (ns.foldl (discover c u) (todo, f)).2 := by
  induction ns generalizing todo f with
  | nil => exact hinv
  | cons v vs ih =>
    rw [List.foldl_cons]
    by_cases h0 : f.label.getD v 0 = 0
    · rw [discover_zero h0]
      have hv : v < n := hns v List.mem_cons_self
      have hvl : v < f.label.size := hinv.label_size ▸ hv
      have hvp : v < f.parent.size := hinv.parent_size ▸ hv
      refine ih _ _ (fun w hw ↦ hns w (List.mem_cons_of_mem _ hw)) ?_ ?_
      · change (f.label.set! v c).getD u 0 ≠ 0
        rw [getD_set!]
        by_cases h : v = u ∧ v < f.label.size
        · rw [ite_eq_left h]; exact hc
        · rw [ite_eq_right h]; exact hu
      · refine ⟨(Array.size_set! _ _ _).trans hinv.label_size,
          (Array.size_set! _ _ _).trans hinv.parent_size, fun w hw ↦ ?_⟩
        change GoodChain (f.parent.set! v u) (f.label.set! v c) s
          (n - unlabeledCount (f.label.set! v c)) w
        change (f.label.set! v c).getD w 0 ≠ 0 at hw
        have hcount := unlabeledCount_set hvl h0 hc
        have hle := unlabeledCount_le f.label
        rw [hinv.label_size] at hle
        have hbound : n - unlabeledCount (f.label.set! v c) =
            n - unlabeledCount f.label + 1 := by omega
        rw [hbound]
        by_cases hvw : v = w
        · subst hvw
          have hun : u < n := hinv.label_size ▸ lt_size_of_getD_ne_zero hu
          refine ⟨hw, Or.inr ⟨?_, ?_⟩⟩
          · rw [Array.size_set!, getD_set!, ite_eq_left ⟨rfl, hvp⟩, hinv.parent_size]
            exact hun
          · rw [Array.size_set!, getD_set!, ite_eq_left ⟨rfl, hvp⟩]
            exact goodChain_set h0 (hinv.chain u hu)
        · rw [getD_set!, ite_eq_right (fun h ↦ hvw h.1)] at hw
          exact goodChain_succ (goodChain_set h0 (hinv.chain w hw))
    · rw [discover_ne_zero h0]
      exact ih _ _ (fun w hw ↦ hns w (List.mem_cons_of_mem _ hw)) hu hinv

private theorem explore_chain {adj : Array (List Nat)} {s c : Nat} (hc : c ≠ 0)
    (hrange : ∀ u v, v ∈ adj.getD u [] → v < adj.size) (fuel : Nat) (todo : List Nat)
    (f : Forest) (htodo : ∀ u ∈ todo, f.label.getD u 0 ≠ 0) (hinv : ChainInv adj.size s f) :
    ChainInv adj.size s (explore adj c fuel todo f) := by
  induction fuel generalizing todo f with
  | zero => exact hinv
  | succ fuel ih =>
    cases todo with
    | nil => exact hinv
    | cons u todo =>
      have hu := htodo u List.mem_cons_self
      have spec := fold_discover_spec (u := u) hc (adj.getD u []) todo f
        fun v hv ↦ hinv.label_size ▸ hrange u v hv
      have chain := fold_discover_chain (s := s) hc (adj.getD u []) todo f
        (fun v hv ↦ hrange u v hv) hu hinv
      change ChainInv adj.size s
        (match (adj.getD u []).foldl (discover c u) (todo, f) with
          | (todo, f) => explore adj c fuel todo f)
      generalize (adj.getD u []).foldl (discover c u) (todo, f) = r at spec chain ⊢
      obtain ⟨todo₁, f₁⟩ := r
      refine ih todo₁ f₁ ?_ chain
      intro w hw hz
      rcases spec.pushed w hw with h | h
      · have h0 := htodo w (List.mem_cons_of_mem _ h)
        rcases spec.frame w with h' | ⟨h', _⟩
        · exact h0 (h'.symm.trans hz)
        · exact h0 h'
      · exact hc (h.symm.trans hz)

private theorem unlabeledCount_replicate (n : Nat) : unlabeledCount (Array.replicate n 0) = n := by
  unfold unlabeledCount
  rw [Finset.filter_true_of_mem fun v _ ↦ getD_replicate_zero n v, Array.size_replicate,
    Finset.card_range]

/-- **The final traversal finds a path.** If the source is below the vertex count and the edges
of the list, all with endpoints below it, join the source to the target, `pathAtCutoff`
returns a vertex list. -/
private theorem pathAtCutoff_complete {α : Type*} (g : SearchState α) (low : List (IndexedEdge α))
    (hin : ∀ e ∈ low, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount)
    (hreach : Relation.ReflTransGen (fun a b ↦ ∃ e ∈ low, incident e a b) g.source g.target) :
    ∃ path, pathAtCutoff g low = some path := by
  have hsize := adjacency_size g.vertexCount low
  have hrange (u v : Nat) (h : v ∈ (adjacency g.vertexCount low).getD u []) :
      v < (adjacency g.vertexCount low).size := by
    obtain ⟨e, he, hinc⟩ := incident_of_mem_adjacency low h
    rw [hsize]
    exact incident_right_lt (hin e he) hinc
  let f0 : Forest := ⟨(Array.replicate g.vertexCount 0).set! g.source 1,
    Array.replicate g.vertexCount g.vertexCount, 1⟩
  have hs' : g.source < (Array.replicate g.vertexCount 0).size := by
    rw [Array.size_replicate]; exact hs
  have hlab0 (w : Nat) : f0.label.getD w 0 = if g.source = w then 1 else 0 := by
    change ((Array.replicate g.vertexCount 0).set! g.source 1).getD w 0 = _
    rw [getD_set!, getD_replicate_zero]
    by_cases hw : g.source = w
    · rw [ite_eq_left ⟨hw, hs'⟩, ite_eq_left hw]
    · rw [ite_eq_right (fun h ↦ hw h.1), ite_eq_right hw]
  have hzero : unlabeledCount f0.label + 1 = g.vertexCount := by
    have h := unlabeledCount_set hs' (getD_replicate_zero _ _) one_ne_zero
    rw [unlabeledCount_replicate] at h
    exact h
  have hsize0 : f0.label.size = (adjacency g.vertexCount low).size := by
    rw [hsize]; exact (Array.size_set! _ _ _).trans (Array.size_replicate ..)
  have only_s (w : Nat) (hw : f0.label.getD w 0 ≠ 0) : w = g.source := by
    rw [hlab0] at hw
    by_cases h : g.source = w
    · exact h.symm
    · rw [ite_eq_right h] at hw; exact absurd rfl hw
  have spec := explore_spec (s := g.source) hrange one_ne_zero g.vertexCount [g.source] f0 hsize0
    (by intro u hu; rw [List.mem_singleton.mp hu, hlab0, ite_eq_left rfl])
    (by intro v hv; rw [only_s v (by rw [hv]; exact one_ne_zero)])
    (by
      intro u hu hus
      exact absurd (List.mem_singleton.mpr (only_s u (by rw [hu]; exact one_ne_zero))) hus)
    (by simp only [List.length_singleton]; omega)
  have chain := explore_chain (s := g.source) one_ne_zero hrange g.vertexCount [g.source] f0
    (by intro u hu; rw [List.mem_singleton.mp hu, hlab0, ite_eq_left rfl]; exact one_ne_zero)
    ⟨hsize0, by rw [hsize]; exact Array.size_replicate .., fun w hw ↦ by
      rw [only_s w hw, hsize]
      have hb : g.vertexCount - unlabeledCount f0.label = 0 + 1 := by omega
      rw [hb]
      exact ⟨by rw [hlab0, ite_eq_left rfl]; exact one_ne_zero, Or.inl rfl⟩⟩
  unfold pathAtCutoff
  change ∃ path, recover
    (explore (adjacency g.vertexCount low) 1 g.vertexCount [g.source] f0).parent
    g.source g.vertexCount g.target [] = some path
  generalize explore (adjacency g.vertexCount low) 1 g.vertexCount [g.source] f0 = f at spec chain
  -- Labels after the exploration are `0` or `1`, and the labelled set is closed.
  have one (w : Nat) (hw : f.label.getD w 0 ≠ 0) : f.label.getD w 0 = 1 := by
    rcases spec.frame w with h | ⟨_, h⟩
    · rw [h, only_s w (h ▸ hw), hlab0, ite_eq_left rfl]
    · exact h
  have reach : ∀ v, Relation.ReflTransGen (fun a b ↦ ∃ e ∈ low, incident e a b) g.source v →
      f.label.getD v 0 = 1 := by
    intro v hv
    induction hv with
    | refl =>
      rcases spec.frame g.source with h | ⟨h, _⟩
      · rw [h, hlab0, ite_eq_left rfl]
      · rw [hlab0, ite_eq_left rfl] at h; exact absurd h one_ne_zero
    | tail _ hbc ih =>
      obtain ⟨e, he, hinc⟩ := hbc
      exact one _ (spec.closed _ ih _ ((adjacency_linked_iff hin _ _).mpr ⟨e, he, hinc⟩))
  have ht := reach g.target hreach
  have hgood := chain.chain g.target (by rw [ht]; exact one_ne_zero)
  rw [hsize] at hgood
  exact recover_of_goodChain [] (goodChain_mono (Nat.sub_le _ _) hgood)

/-- **The executable search answers whenever the endpoints are joined.** For an input whose
source, target and edge endpoints are below its vertex count, whose endpoints differ and whose
keys are distinct, `bottleneckPathCounted` returns a cutoff and a vertex list if some key bound
admits a chain from the source to the target. -/
private theorem bottleneckPathCounted_complete {α : Type*} [LinearOrder α] (g : SearchState α)
    (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) (ht : g.target < g.vertexCount) (hne : g.source ≠ g.target)
    (hd : (g.edges.map IndexedEdge.key).Nodup) {b : α}
    (hb : Relation.ReflTransGen (JoinedAtMost g.edges b) g.source g.target) :
    ∃ cutoff path, (bottleneckPathCounted g).ret = some (cutoff, path) := by
  obtain ⟨x, hx⟩ := search_complete (g.edges.length + 1) g hin hs ht hne hd
    (Nat.lt_succ_self _) b hb
  have hxreach := (search_sound _ g hin hs ht hne x hx).1
  have hlow : ∀ e ∈ g.edges.filter (fun e ↦ decide (e.key ≤ x)),
      e.left < g.vertexCount ∧ e.right < g.vertexCount :=
    fun e he ↦ hin e (List.mem_filter.mp he).1
  obtain ⟨path, hpath⟩ := pathAtCutoff_complete g _ hlow hs (by rw [lowRel_eq]; exact hxreach)
  refine ⟨x, path, ?_⟩
  unfold bottleneckPathCounted
  split
  · rename_i hc
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true] at hc
    exfalso
    rcases hc with ((h | h) | h) | ⟨e, he, h | h⟩
    · exact hne h
    · omega
    · omega
    · have := (hin e he).1; omega
    · have := (hin e he).2; omega
  · rw [TimeM.ret_bind, hx]
    simp only [TimeM.ret_bind, filterComparisons, TimeM.ret_pure]
    rw [hpath]

end Cslib.Algorithms.Lean.BottleneckSearch

/-! ### Original weights through the tie-breaking wrapper -/

namespace Cslib.Algorithms.Lean.BottleneckSearch

theorem mem_indexedEdges {α : Type*} {xs : List (IndexedEdge α)}
    {e' : IndexedEdge (α ×ₗ Nat)} (h : e' ∈ indexedEdges xs) :
    ∃ e ∈ xs, ∃ i, e'.left = e.left ∧ e'.right = e.right ∧ e'.key = toLex (e.key, i) := by
  unfold indexedEdges at h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact ⟨p.1, List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp), p.2, rfl, rfl, rfl⟩

private theorem indexedEdges_mem {α : Type*} {xs : List (IndexedEdge α)} {e : IndexedEdge α}
    (h : e ∈ xs) : ∃ i < xs.length,
      (⟨e.left, e.right, toLex (e.key, i)⟩ : IndexedEdge (α ×ₗ Nat)) ∈ indexedEdges xs := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  refine ⟨i, hi, ?_⟩
  unfold indexedEdges
  exact List.mem_map.mpr
    ⟨(xs[i], i), List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi), rfl⟩

private theorem fst_le_of_toLex_le {α : Type*} [LinearOrder α] {a : α} {i : Nat}
    {κ : α ×ₗ Nat} (h : toLex (a, i) ≤ κ) : a ≤ (ofLex κ).1 := by
  rw [← toLex_ofLex κ, Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

private theorem incident_congr {α β : Type*} {e : IndexedEdge α} {e' : IndexedEdge β}
    (hl : e'.left = e.left) (hr : e'.right = e.right) {u v : Nat} (h : incident e' u v) :
    incident e u v := by
  unfold incident at h ⊢
  rw [hl, hr] at h
  exact h

private theorem indexed_reach_weight {α : Type*} [LinearOrder α] {xs : List (IndexedEdge α)}
    {κ : α ×ₗ Nat} {u v : Nat}
    (h : Relation.ReflTransGen (JoinedAtMost (indexedEdges xs) κ) u v) :
    Relation.ReflTransGen (JoinedAtMost xs (ofLex κ).1) u v := by
  refine Relation.ReflTransGen.mono ?_ _ _ h
  rintro a b ⟨e', he', hkey, hinc⟩
  obtain ⟨e, he, i, hl, hr, hk⟩ := mem_indexedEdges he'
  exact ⟨e, he, fst_le_of_toLex_le (hk ▸ hkey), incident_congr hl hr hinc⟩

private theorem weight_reach_indexed {α : Type*} [LinearOrder α] {xs : List (IndexedEdge α)}
    {b : α} {u v : Nat} (h : Relation.ReflTransGen (JoinedAtMost xs b) u v) :
    Relation.ReflTransGen (JoinedAtMost (indexedEdges xs) (toLex (b, xs.length))) u v := by
  refine Relation.ReflTransGen.mono ?_ _ _ h
  rintro a c ⟨e, he, hkey, hinc⟩
  obtain ⟨i, hi, hmem⟩ := indexedEdges_mem he
  refine ⟨_, hmem, ?_, hinc⟩
  change toLex (e.key, i) ≤ toLex (b, xs.length)
  rw [Prod.Lex.toLex_le_toLex]
  rcases lt_or_eq_of_le hkey with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hi.le⟩

theorem bottleneckPathRefined_eq {α : Type*} [LinearOrder α] (g : SearchState α)
    (hst : g.source ≠ g.target) :
    bottleneckPathRefined g =
      (bottleneckPath ⟨g.vertexCount, indexedEdges g.edges, g.source, g.target⟩).map
        fun x ↦ (((ofLex x.1).1 : WithBot α), x.2) := by
  unfold bottleneckPathRefined
  rw [ite_eq_right hst]
  cases bottleneckPath ⟨g.vertexCount, indexedEdges g.edges, g.source, g.target⟩ with
  | none => rfl
  | some r =>
    obtain ⟨κ, p⟩ := r
    rfl

/- **The tie-breaking wrapper is correct for the original weights.** Let the source, target and
edge endpoints be below the vertex count; weights may tie or be negative, and edges may be
parallel or loops. `bottleneckPathRefined` returns a value exactly when the endpoints coincide or
some weight bound admits a chain between them. A returned value is a source-to-target vertex
chain through original edges of weight at most the returned bound, and that bound, bottom for
coincident endpoints, is at most every weight bound admitting a chain. -/
theorem bottleneckPathRefined_correct {α : Type*} [LinearOrder α] (g : SearchState α)
    (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) (ht : g.target < g.vertexCount) :
    ((bottleneckPathRefined g).isSome ↔ g.source = g.target ∨
        ∃ b, Relation.ReflTransGen (JoinedAtMost g.edges b) g.source g.target) ∧
    ∀ w path, bottleneckPathRefined g = some (w, path) →
      path.head? = some g.source ∧ path.getLast? = some g.target ∧
      path.IsChain (fun u v ↦ ∃ e ∈ g.edges, (e.key : WithBot α) ≤ w ∧ incident e u v) ∧
      ∀ b : α, Relation.ReflTransGen (JoinedAtMost g.edges b) g.source g.target → w ≤ b := by
  by_cases hst : g.source = g.target
  · have hres : bottleneckPathRefined g = some (⊥, [g.source]) := by
      unfold bottleneckPathRefined
      rw [ite_eq_left hst, ite_eq_left hs]
    rw [hres]
    refine ⟨⟨fun _ ↦ Or.inl hst, fun _ ↦ rfl⟩, fun w path h ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl, by rw [hst]; rfl, List.isChain_singleton _, fun _ _ ↦ bot_le⟩
  · have hin' : ∀ e ∈ indexedEdges g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount := by
      intro e' he'
      obtain ⟨e, he, _, hl, hr, _⟩ := mem_indexedEdges he'
      rw [hl, hr]
      exact hin e he
    have hd := indexedEdges_keys_nodup g.edges 0
    rw [bottleneckPathRefined_eq g hst]
    refine ⟨⟨fun hsome ↦ ?_, fun hcase ↦ ?_⟩, fun w path h ↦ ?_⟩
    · right
      cases hb : bottleneckPath ⟨g.vertexCount, indexedEdges g.edges, g.source, g.target⟩ with
      | none => rw [hb] at hsome; cases hsome
      | some r =>
        obtain ⟨κ, p⟩ := r
        obtain ⟨_, _, _, hreach, _⟩ := bottleneckPathCounted_sound _ hb
        exact ⟨_, indexed_reach_weight hreach⟩
    · rcases hcase with h | ⟨b, hb⟩
      · exact absurd h hst
      · obtain ⟨κ, p, hκ⟩ := bottleneckPathCounted_complete
          ⟨g.vertexCount, indexedEdges g.edges, g.source, g.target⟩ hin' hs ht hst hd
          (weight_reach_indexed hb)
        change (Option.map _ (bottleneckPathCounted
          ⟨g.vertexCount, indexedEdges g.edges, g.source, g.target⟩).ret).isSome = true
        rw [hκ]
        rfl
    · cases hb : bottleneckPath ⟨g.vertexCount, indexedEdges g.edges, g.source, g.target⟩ with
      | none => rw [hb] at h; cases h
      | some r =>
        obtain ⟨κ, p⟩ := r
        rw [hb] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        obtain ⟨h1, h2, h3, _, hmin⟩ := bottleneckPathCounted_sound _ hb
        refine ⟨h1, h2, h3.imp ?_, fun b hb' ↦ ?_⟩
        · rintro u v ⟨e', he', hkey, hinc⟩
          obtain ⟨e, he, i, hl, hr, hk⟩ := mem_indexedEdges he'
          exact ⟨e, he, WithBot.coe_le_coe.mpr (fst_le_of_toLex_le (hk ▸ hkey)),
            incident_congr hl hr hinc⟩
        · have hle := hmin _ (weight_reach_indexed hb')
          rw [← toLex_ofLex κ, Prod.Lex.toLex_le_toLex] at hle
          refine WithBot.coe_le_coe.mpr ?_
          rcases hle with h | ⟨h, _⟩
          · exact h.le
          · exact h.le

end Cslib.Algorithms.Lean.BottleneckSearch

/-! ### Recovered vertex lists are simple

`recover` follows the one stored predecessor of each vertex and stops at the first visit of the
source. If the walk met a vertex a second time, it would repeat the same vertices, none of them
the source, until the fuel ran out. Every list it returns from an empty suffix therefore has
distinct entries, for every predecessor array: no search invariant on the array is needed.
-/

namespace Cslib.Algorithms.Lean.BottleneckSearch

/-- In a list whose every later entry has the entry before it as stored predecessor, the
predecessor of any entry after the head is in the list. -/
private theorem pred_mem_of_mem {parents : Array Nat} :
    ∀ {v : Nat} {acc : List Nat},
      (v :: acc).IsChain (fun x y ↦ parents.getD y parents.size = x) →
      ∀ {w : Nat}, w ∈ acc → parents.getD w parents.size ∈ v :: acc
  | _, [], _, _, hw => absurd hw List.not_mem_nil
  | _, _ :: _, hchain, _, hw => by
    obtain ⟨hva, hrest⟩ := List.isChain_cons_cons.mp hchain
    rcases List.mem_cons.mp hw with rfl | hw
    · rw [hva]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (pred_mem_of_mem hrest hw)

/-- Once `recover` meets a vertex it has already visited, it returns nothing: it is caught in a
cycle of visited vertices, none of which is the source. -/
private theorem recover_eq_none_of_mem {parents : Array Nat} {s : Nat} :
    ∀ (fuel : Nat) {v : Nat} {acc : List Nat}, (∀ a ∈ acc, a ≠ s) →
      (v :: acc).IsChain (fun x y ↦ parents.getD y parents.size = x) → v ∈ acc →
        recover parents s fuel v acc = none
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, v, acc, hs, hchain, hv => by
    have hvs : v ≠ s := hs v hv
    simp only [recover]
    rw [ite_eq_right (by rw [beq_iff_eq]; exact hvs)]
    split
    · refine recover_eq_none_of_mem fuel ?_ (List.IsChain.cons_cons rfl hchain)
        (pred_mem_of_mem hchain hv)
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hvs
      · exact hs a ha
    · rfl

private theorem recover_nodup {parents : Array Nat} {s : Nat} :
    ∀ (fuel : Nat) {v : Nat} {acc result : List Nat}, acc.Nodup → (∀ a ∈ acc, a ≠ s) →
      (v :: acc).IsChain (fun x y ↦ parents.getD y parents.size = x) →
        recover parents s fuel v acc = some result → result.Nodup
  | 0, _, _, _, _, _, _, h => by simp [recover] at h
  | fuel + 1, v, acc, result, hnd, hs, hchain, h => by
    by_cases hv : v ∈ acc
    · rw [recover_eq_none_of_mem (fuel + 1) hs hchain hv] at h
      cases h
    · simp only [recover] at h
      split at h
      · cases h
        exact List.nodup_cons.mpr ⟨hv, hnd⟩
      · rename_i hvs
        split at h
        · refine recover_nodup fuel (List.nodup_cons.mpr ⟨hv, hnd⟩) ?_
            (List.IsChain.cons_cons rfl hchain) h
          intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact fun h ↦ hvs (by rw [beq_iff_eq]; exact h)
          · exact hs a ha
        · cases h

/-- **Recovered paths are simple.** For every predecessor array, source, fuel and start vertex,
a vertex list returned by `recover` from an empty suffix has no repeated vertex. -/
private theorem recover_nil_nodup {parents : Array Nat} {s fuel t : Nat} {result : List Nat}
    (h : recover parents s fuel t [] = some result) : result.Nodup :=
  recover_nodup fuel List.nodup_nil (fun _ h ↦ absurd h List.not_mem_nil)
    (List.isChain_singleton _) h

/-- Every vertex list returned by the final traversal has distinct entries. -/
private theorem pathAtCutoff_nodup {α : Type*} (g : SearchState α) (low : List (IndexedEdge α))
    {path : List Nat} (h : pathAtCutoff g low = some path) : path.Nodup := by
  unfold pathAtCutoff at h
  exact recover_nil_nodup h

/- **The counted executable returns a simple path.** A vertex list returned by
`bottleneckPathCounted` has distinct entries. -/
theorem bottleneckPathCounted_path_nodup {α : Type*} [LinearOrder α] (g : SearchState α)
    {cutoff : α} {path : List Nat} (h : (bottleneckPathCounted g).ret = some (cutoff, path)) :
    path.Nodup := by
  unfold bottleneckPathCounted at h
  split at h
  · simp at h
  · rw [TimeM.ret_bind] at h
    split at h
    · simp at h
    · simp only [TimeM.ret_bind, filterComparisons, TimeM.ret_pure] at h
      split at h
      · contradiction
      · rename_i found hfound
        cases h
        exact pathAtCutoff_nodup g _ hfound

/- **The tie-breaking wrapper returns a simple optimal path.** Let the source, target and edge
endpoints be below the vertex count. A vertex list returned by `bottleneckPathRefined` has
distinct entries, starts at the source, ends at the target, and joins consecutive entries by
original edges of weight at most the returned bound. -/
theorem bottleneckPathRefined_simple {α : Type*} [LinearOrder α] (g : SearchState α)
    (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) (ht : g.target < g.vertexCount)
    {w : WithBot α} {path : List Nat} (h : bottleneckPathRefined g = some (w, path)) :
    path.Nodup ∧ path.head? = some g.source ∧ path.getLast? = some g.target ∧
      path.IsChain (fun u v ↦ ∃ e ∈ g.edges, (e.key : WithBot α) ≤ w ∧ incident e u v) := by
  obtain ⟨h1, h2, h3, _⟩ := (bottleneckPathRefined_correct g hin hs ht).2 w path h
  refine ⟨?_, h1, h2, h3⟩
  by_cases hst : g.source = g.target
  · unfold bottleneckPathRefined at h
    rw [ite_eq_left hst, ite_eq_left hs] at h
    cases h
    exact List.nodup_singleton _
  · rw [bottleneckPathRefined_eq g hst] at h
    cases hb : bottleneckPath ⟨g.vertexCount, indexedEdges g.edges, g.source, g.target⟩ with
    | none => rw [hb] at h; cases h
    | some r =>
      obtain ⟨κ, p⟩ := r
      rw [hb] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact bottleneckPathCounted_path_nodup _ hb

end Cslib.Algorithms.Lean.BottleneckSearch
