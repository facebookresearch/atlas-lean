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

For linearly ordered keys and in-range source, target and edge endpoints, each lower-median
reduction preserves source-to-target reachability at every threshold. For distinct source and
target joined at some threshold, the tie-breaking wrapper recovers a simple path in the
original graph at the least such threshold. Coincident endpoints give a singleton path at `⊥`.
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

private theorem getD_set! {β : Type*} (l : Array β) (i : Nat) (x d : β) (w : Nat) :
    (l.set! i x).getD w d = if i = w ∧ i < l.size then x else l.getD w d := by
  simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  grind

private theorem mem_modify_cons {adj : Array (List Nat)} {i u a v : Nat} (hu : u < adj.size) :
    v ∈ (adj.modify i (a :: ·)).getD u [] ↔ v ∈ adj.getD u [] ∨ i = u ∧ a = v := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  grind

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
    simp [or_assoc]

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
  have := h w
  simp only [getD_set!, Array.size_set!]
  grind

private theorem discover_parentSound {adj : Array (List Nat)} {color u v : Nat}
    (state : List Nat × Forest) (h : parentSound adj state.2.parent)
    (edge : v ∈ adj.getD u []) : parentSound adj (discover color u state v).2.parent := by
  unfold discover
  grind [parentSound_set]

private theorem fold_discover_parentSound {adj : Array (List Nat)} {color u : Nat}
    (neighbors : List Nat) (state : List Nat × Forest)
    (h : parentSound adj state.2.parent) (hm : ∀ v ∈ neighbors, v ∈ adj.getD u []) :
    parentSound adj (neighbors.foldl (discover color u) state).2.parent := by
  induction neighbors generalizing state with
  | nil => exact h
  | cons v vs ih =>
    exact ih _ (discover_parentSound _ h (hm v List.mem_cons_self))
      fun w hw ↦ hm w (List.mem_cons_of_mem _ hw)

private theorem explore_parentSound (adj : Array (List Nat)) (color fuel : Nat)
    (todo : List Nat) (f : Forest) (h : parentSound adj f.parent) :
    parentSound adj (explore adj color fuel todo f).parent := by
  induction fuel generalizing todo f with
  | zero => exact h
  | succ fuel ih =>
    cases todo with
    | nil => exact h
    | cons u todo => exact ih _ _ (fold_discover_parentSound _ _ h fun _ hv ↦ hv)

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
    | none => simpa [h] using ih.cons e.key
    | some e' => simpa [h, hf e e' h] using ih.cons_cons e.key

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
  intro low high
  have rank := TimeM.medianOfMedians_set_rank hd hp
  rw [List.Nodup.card_eq_countP hd, List.countP_eq_length_filter, List.filter_map,
    List.length_map] at rank
  have hlow : low.length = (g.edges.length - 1) / 2 + 1 := rank
  have hsum : g.edges.length = low.length + high.length := by
    simpa [low, high, ← not_le] using
      List.length_eq_length_filter_add (l := g.edges) fun e ↦ e.key ≤ pivot
  have hnodup (p : IndexedEdge α → Bool) : ((g.edges.filter p).map IndexedEdge.key).Nodup :=
    hd.sublist (List.filter_sublist.map _)
  dsimp only [reduceRound]
  split
  · have hs := keepComponent_keys_sublist g low (forest (adjacency g.vertexCount low)).label
    have := hs.length_le
    simp only [List.length_map] at this
    exact ⟨by omega, (hnodup _).sublist hs⟩
  · have hs := contractComponents_keys_sublist g high (forest (adjacency g.vertexCount low))
    have := hs.length_le
    simp only [List.length_map] at this
    exact ⟨by omega, (hnodup _).sublist hs⟩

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

private theorem search_comparisons_le {α : Type*} [LinearOrder α] (fuel : Nat)
    (g : SearchState α) : (search fuel g).time ≤ 246 * g.edges.length := by
  induction fuel generalizing g with
  | zero => simp [search]
  | succ fuel ih =>
    rcases h : g.edges with _ | ⟨e₁, _ | ⟨e₂, rest⟩⟩
    · simp [search, h]
    · simp [search, h]
    · have hc := TimeM.medianOfMedians_time ((e₁ :: e₂ :: rest).map IndexedEdge.key)
        (((e₁ :: e₂ :: rest).length - 1) / 2)
      simp only [search, h, TimeM.time_bind, filterComparisons, List.length_map] at hc ⊢
      split
      · simp only [TimeM.time_pure]
        omega
      · simp only [TimeM.time_bind]
        split
        · grind
        · simp only [TimeM.time_pure]
          omega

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
      obtain rfl := Option.some.inj done
      exact ⟨by simpa using hs, rfl, chain⟩
    · split at done
      · rename_i hu
        obtain ⟨hstart, hend, hchain⟩ :=
          ih (List.isChain_cons_cons.mpr ⟨edge _ hu, chain⟩) done
        exact ⟨hstart, by simpa using hend, hchain⟩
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
  suffices h : ∀ adj, (edges.foldl addToAdjacency adj).size = adj.size by simp [adjacency, h]
  induction edges <;> simp_all [addToAdjacency]

theorem incident_of_mem_adjacency {α : Type*} (edges : List (IndexedEdge α))
    {n u v : Nat} (hm : v ∈ (adjacency n edges).getD u []) : ∃ e ∈ edges, incident e u v := by
  by_cases hu : u < n
  · exact (mem_adjacency_iff edges hu).mp hm
  · simp [Array.getD_eq_getD_getElem?, adjacency_size, hu] at hm

private theorem parentSound_replicate (adj : Array (List Nat)) (n : Nat) :
    parentSound adj (Array.replicate n n) := by
  intro v
  simp only [Array.size_replicate, Array.getD_eq_getD_getElem?, Array.getD_getElem?]
  by_cases hv : v < n <;> simp [hv]

private theorem pathAtCutoff_sound {α : Type*} (g : SearchState α) (low : List (IndexedEdge α))
    {path : List Nat} (h : pathAtCutoff g low = some path) :
    path.head? = some g.source ∧ path.getLast? = some g.target ∧
      path.IsChain (fun u v ↦ ∃ e ∈ low, incident e u v) := by
  have edges := explore_parentSound (adjacency g.vertexCount low) 1 g.vertexCount [g.source]
    ⟨(Array.replicate g.vertexCount 0).set! g.source 1,
      Array.replicate g.vertexCount g.vertexCount, 1⟩ (parentSound_replicate _ _)
  obtain ⟨hs, ht, chain⟩ := recover_sound (R := fun u v ↦ v ∈ (adjacency _ low).getD u [])
    _ g.source edges (List.isChain_singleton _) h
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

/- Ties in input weights do not produce duplicate comparison keys. -/
theorem indexedEdges_keys_nodup {α : Type*} (xs : List (IndexedEdge α)) (start : Nat) :
    ((indexedEdges xs start).map IndexedEdge.key).Nodup := by
  refine List.Nodup.of_map (fun k : α ×ₗ Nat ↦ (ofLex k).2) ?_
  simpa [indexedEdges, Function.comp_def, List.zipIdx_map_snd] using List.nodup_range'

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

/-! ### Component labels of the low-edge forest

The theorems below are about the executable `adjacency`, `discover`, `explore` and `forest`
above, unchanged. An exploration of one colour keeps a worklist of labelled vertices whose
neighbours may still be unlabelled; a vertex leaves the worklist only after all its neighbours
have labels. The fuel argument charges each round to one worklist entry, and each entry to
one previously unlabelled vertex.
-/

/- The number of in-range vertices with the unlabelled value `0`. -/
@[expose] def unlabeledCount (label : Array Nat) : Nat :=
  ((Finset.range label.size).filter fun v ↦ label.getD v 0 = 0).card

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
    grind
  unfold unlabeledCount
  rw [hset, Finset.card_erase_add_one (by simp_all)]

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
    have hvs : ∀ w ∈ vs, w < f.label.size := fun w hw ↦ hns w (List.mem_cons_of_mem _ hw)
    by_cases h0 : f.label.getD v 0 = 0
    · rw [discover_zero h0]
      have hcount := unlabeledCount_set hv h0 hc
      obtain ⟨size, count, keep, pushed, frame, done, measure⟩ := ih (v :: todo)
        { f with label := f.label.set! v c, parent := f.parent.set! v u } (by simpa using hvs)
      simp only [getD_set!, Array.size_set!, List.length_cons] at size frame measure
      generalize vs.foldl _ _ = r at *
      refine ⟨size, count, fun w h ↦ keep _ (List.mem_cons_of_mem _ h), ?_, ?_, ?_, by omega⟩ <;>
        grind
    · rw [discover_ne_zero h0]
      obtain ⟨size, count, keep, pushed, frame, done, measure⟩ := ih todo f hvs
      generalize vs.foldl _ _ = r at *
      exact ⟨size, count, keep, pushed, by grind, by grind, measure⟩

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
    obtain rfl : todo = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨hsize, rfl, fun _ ↦ Or.inl rfl, hsound, fun u hu ↦ hfront u hu List.not_mem_nil⟩
  | succ fuel ih =>
    cases todo with
    | nil =>
      exact ⟨hsize, rfl, fun _ ↦ Or.inl rfl, hsound, fun u hu ↦ hfront u hu List.not_mem_nil⟩
    | cons u todo =>
      have hu := htodo u List.mem_cons_self
      have spec := fold_discover_spec (u := u) hc (adj.getD u []) todo f
        fun v hv ↦ hsize ▸ hrange u v hv
      simp only [explore]
      generalize (adj.getD u []).foldl (discover c u) (todo, f) = r at spec ⊢
      obtain ⟨size, count, keep, pushed, frame, done, measure⟩ := spec
      have next := ih r.1 r.2 (size.trans hsize) (by grind) ?_ (by grind)
        (by simp only [List.length_cons] at hfuel; omega)
      · refine ⟨next.size, next.count.trans count, fun v ↦ ?_, next.sound, next.closed⟩
        rcases frame v with h | ⟨h, hv, _⟩
        · rw [← h]; exact next.frame v
        · exact Or.inr ⟨h, ((next.frame v).resolve_right fun H ↦ hc (hv.symm.trans H.1)).trans hv⟩
      · intro v hv
        rcases frame v with h | ⟨_, _, _, h⟩
        · exact hsound v (h ▸ hv)
        · exact (hsound u hu).tail h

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
  split
  · rename_i h0
    rw [beq_iff_eq] at h0
    have hs' : s < f.label.size := hinv.size ▸ hs
    have only_s (v : Nat) (hv : (if s = v then f.count + 1 else f.label.getD v 0) =
        f.count + 1) : v = s := by
      split at hv
      · exact Eq.symm ‹s = v›
      · exact absurd hv (Nat.ne_of_lt (Nat.lt_succ_of_le (hinv.le_count v)))
    have spec := explore_spec (s := s) hrange f.count.succ_ne_zero adj.size [s]
      { f with label := f.label.set! s (f.count + 1), count := f.count + 1 }
    simp only [getD_set!, hs', and_true, Array.size_set!, List.mem_singleton,
      List.length_singleton] at spec
    replace spec := spec hinv.size (by simp) (fun v hv ↦ by rw [only_s v hv])
      (fun u hu hus ↦ False.elim (hus (only_s u hu))) (by
        rw [Nat.add_comm, unlabeledCount_set hs' h0 f.count.succ_ne_zero]
        exact (unlabeledCount_le f.label).trans_eq hinv.size)
    generalize explore _ _ _ _ _ = f' at spec ⊢
    have fresh : f'.label.getD s 0 = f.count + 1 := by
      simpa [getD_set!, hs'] using spec.frame s
    have frame (v : Nat) : f'.label.getD v 0 = f.label.getD v 0 ∨
        (f.label.getD v 0 = 0 ∧ f'.label.getD v 0 = f.count + 1) := by
      by_cases h : s = v
      · subst v; exact Or.inr ⟨h0, fresh⟩
      · simpa only [getD_set!, h, false_and, ite_false] using spec.frame v
    have keep (v : Nat) (hv : f.label.getD v 0 ≠ 0) :=
      (frame v).resolve_right fun h ↦ hv h.1
    refine ⟨⟨spec.size, ?_, ?_, ?_, ?_⟩, keep, by simp [fresh]⟩
    · intro v
      rw [spec.count]
      rcases frame v with h | ⟨_, h⟩
      · exact h.trans_le (Nat.le_succ_of_le (hinv.le_count v))
      · exact h.le
    · intro u v hu hv
      rcases frame u with h | ⟨hu0, hu'⟩
      · have hu0 : f.label.getD u 0 ≠ 0 := h ▸ hu
        have hv' := hinv.closed u v hu0 hv
        rw [keep v (hv' ▸ hu0), hv', h]
      · have hv0 := spec.closed u hu' v hv
        rcases frame v with h | ⟨_, h⟩
        · have hvu := hinv.closed v u (h ▸ hv0) (hsymm u v hv)
          exact absurd (h.trans (hvu.symm.trans hu0)) hv0
        · exact h.trans hu'.symm
    · intro u v hu huv
      by_cases h : f'.label.getD u 0 = f.count + 1
      · have back := Relation.ReflTransGen.mono (fun a b h ↦ hsymm b a h) _ _ (spec.sound u h).swap
        exact back.trans (spec.sound v (huv ▸ h))
      · have oldU := (frame u).resolve_right fun h' ↦ h h'.2
        have oldV := (frame v).resolve_right fun h' ↦ h (huv.trans h'.2)
        exact hinv.sound u v (oldU ▸ hu) (oldU.symm.trans (huv.trans oldV))
    · intro c hc hc'
      rw [spec.count] at hc'
      change c ≤ f.count + 1 at hc'
      rcases Nat.lt_or_eq_of_le hc' with h | rfl
      · obtain ⟨v, hv⟩ := hinv.used c hc (Nat.le_of_lt_succ h)
        exact ⟨v, (keep v (hv ▸ hc.ne')).trans hv⟩
      · exact ⟨s, fresh⟩
  · exact ⟨hinv, fun _ _ ↦ rfl, fun h ↦ ‹¬_› (beq_iff_eq.mpr h)⟩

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
    have h1 := forestStep_spec hrange hsymm hinv (hl s List.mem_cons_self)
    have h2 := ih (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)) _ h1.1
    exact ⟨h2.1, by grind, by grind⟩

private theorem getD_replicate {β : Type*} {d : β} (n v : Nat) :
    (Array.replicate n d).getD v d = d := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

/-- The label invariant at the end of `forest`, where every vertex has a nonzero label. -/
private theorem forest_spec {adj : Array (List Nat)}
    (hrange : ∀ u v, v ∈ adj.getD u [] → v < adj.size)
    (hsymm : ∀ u v, v ∈ adj.getD u [] → u ∈ adj.getD v []) :
    LabelInv adj (forest adj) ∧ ∀ v < adj.size, (forest adj).label.getD v 0 ≠ 0 := by
  rw [forest_eq_foldl]
  have init : LabelInv adj ⟨Array.replicate adj.size 0, Array.replicate adj.size adj.size, 0⟩ :=
    ⟨Array.size_replicate .., fun v ↦ (getD_replicate _ v).le,
      fun u _ hu _ ↦ absurd (getD_replicate _ u) hu,
      fun u _ hu _ ↦ absurd (getD_replicate _ u) hu,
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

/-! ### The low-edge graph and the contraction branch of `reduceRound` -/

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

/-- Let `S` map each vertex of `p` to at most one vertex of `r`. Assume vertices with the same
image can reach one another in `p`, every `r`-edge lifts to a `p`-edge, and each `p`-edge from
a mapped vertex ends at a vertex whose image is reachable from the first image. If `S` maps `s`
to `s'` and `t` to `t'`, then `s'` reaches `t'` in `r` exactly when `s` reaches `t` in `p`. -/
private theorem reachable_iff_of_simulation {p r S : Nat → Nat → Prop}
    (unique : ∀ x X Y, S x X → S x Y → X = Y)
    (fiber : ∀ x y X, S x X → S y X → Relation.ReflTransGen p x y)
    (lift : ∀ X Y, r X Y → ∃ x y, S x X ∧ S y Y ∧ p x y)
    (project : ∀ x y X, S x X → p x y → ∃ Y, S y Y ∧ Relation.ReflTransGen r X Y)
    {s t s' t' : Nat} (hs : S s s') (ht : S t t') :
    Relation.ReflTransGen r s' t' ↔ Relation.ReflTransGen p s t := by
  constructor
  · intro h
    induction h generalizing t with
    | refl => exact fiber _ _ _ hs ht
    | tail _ hr ih =>
      obtain ⟨x, y, hx, hy, hp⟩ := lift _ _ hr
      exact ((ih hx).tail hp).trans (fiber _ _ _ hy ht)
  · intro h
    obtain ⟨Y, hY, h⟩ : ∃ Y, S t Y ∧ Relation.ReflTransGen r s' Y := by
      clear ht
      induction h with
      | refl => exact ⟨_, hs, .refl⟩
      | tail _ hp ih =>
        obtain ⟨X, hX, hr⟩ := ih
        exact (project _ _ _ hX hp).imp fun _ h ↦ ⟨h.1, hr.trans h.2⟩
    exact unique _ _ _ hY ht ▸ h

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

private theorem mem_contractComponents_edges {α : Type*} {g : SearchState α}
    {high : List (IndexedEdge α)} {f : Forest} {e' : IndexedEdge α} :
    e' ∈ (contractComponents g high f).edges ↔ ∃ e ∈ high,
      f.label.getD e.left 0 - 1 ≠ f.label.getD e.right 0 - 1 ∧
        e' = ⟨f.label.getD e.left 0 - 1, f.label.getD e.right 0 - 1, e.key⟩ := by
  simp only [contractComponents, List.mem_filterMap]
  grind

/-! ### Both branches of `reduceRound` keep every threshold

Suppose the keys are linearly ordered and the source, target and edge endpoints are in range.
On the two pivot filters used by `search`, `reduceRound` preserves these bounds and preserves
source-to-target reachability at every threshold. The keep branch uses the injective numbering
computed by `compact`.
-/

/-- For linearly ordered keys, suppose the source, target and edge endpoints are in range and
edges of key at most the pivot do not join the source to the target. Contracting the components
of those edges and retaining the heavier edges between components gives distinct source and
target, keeps all endpoints in range and preserves reachability between source and target at
every threshold. -/
private theorem contractComponents_reachable_iff {α : Type*} [LinearOrder α] (g : SearchState α)
    (pivot : α) (hin : ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount)
    (hs : g.source < g.vertexCount) (ht : g.target < g.vertexCount)
    (hsep : ¬Relation.ReflTransGen (JoinedAtMost g.edges pivot) g.source g.target) :
    let low := g.edges.filter (fun e ↦ decide (e.key ≤ pivot))
    let high := g.edges.filter (fun e ↦ decide (pivot < e.key))
    let child := contractComponents g high (forest (adjacency g.vertexCount low))
    (child.source < child.vertexCount ∧ child.target < child.vertexCount ∧
      (∀ e ∈ child.edges, e.left < child.vertexCount ∧ e.right < child.vertexCount) ∧
      child.source ≠ child.target) ∧
    ∀ b, Relation.ReflTransGen (JoinedAtMost child.edges b) child.source child.target ↔
      Relation.ReflTransGen (JoinedAtMost g.edges b) g.source g.target := by
  intro low high child
  have hhigh (e : IndexedEdge α) (he : e ∈ high) : e ∈ g.edges ∧ pivot < e.key := by
    simpa [high] using he
  obtain ⟨_, hpos, _, _, heq⟩ :=
    forest_adjacency_labels fun e he ↦ hin e (List.mem_filter.mp he : e ∈ g.edges ∧ _).1
  rw [lowRel_eq] at heq
  let comp (u : Nat) := (forest (adjacency g.vertexCount low)).label.getD u 0 - 1
  have comp_lt (u : Nat) (hu : u < g.vertexCount) : comp u < child.vertexCount :=
    Nat.sub_one_lt_of_le (hpos u hu).1 (hpos u hu).2
  have comp_eq (u v : Nat) (hu : u < g.vertexCount) (hv : v < g.vertexCount) :
      comp u = comp v ↔ Relation.ReflTransGen (JoinedAtMost g.edges pivot) u v := by
    rw [← heq u v hu]
    have := (hpos u hu).1
    have := (hpos v hv).1
    dsimp only [comp, low]
    omega
  have hne : child.source ≠ child.target := fun h ↦ hsep ((comp_eq _ _ hs ht).mp h)
  refine ⟨⟨comp_lt _ hs, comp_lt _ ht, fun e' he' ↦ ?_, hne⟩, fun b ↦ ?_⟩
  · obtain ⟨e, he, _, rfl⟩ := mem_contractComponents_edges.mp he'
    have := hin e (hhigh e he).1
    exact ⟨comp_lt _ this.1, comp_lt _ this.2⟩
  rcases lt_or_ge b pivot with hb | hb
  · refine iff_of_false (fun h ↦ ?_) fun h ↦ hsep (joinedAtMost_mono hb.le h)
    rcases Relation.ReflTransGen.cases_tail h with h | ⟨_, _, e', he', hkey, _⟩
    · exact hne h.symm
    · obtain ⟨e, he, _, rfl⟩ := mem_contractComponents_edges.mp he'
      exact (hkey.trans_lt (hb.trans (hhigh e he).2)).false
  · refine reachable_iff_of_simulation (S := fun u U ↦ u < g.vertexCount ∧ comp u = U)
      (by grind) (fun x y X hx hy ↦ joinedAtMost_mono hb
        ((comp_eq x y hx.1 hy.1).mp (hx.2.trans hy.2.symm))) ?_ ?_ ⟨hs, rfl⟩ ⟨ht, rfl⟩
    · rintro X Y ⟨e', he', hkey, hinc⟩
      obtain ⟨e, he, _, rfl⟩ := mem_contractComponents_edges.mp he'
      have he := (hhigh e he).1
      have := hin e he
      rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨e.left, e.right, ⟨this.1, h1⟩, ⟨this.2, h2⟩, e, he, hkey, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨e.right, e.left, ⟨this.2, h1⟩, ⟨this.1, h2⟩, e, he, hkey, Or.inr ⟨rfl, rfl⟩⟩
    · rintro x y _ ⟨hx, rfl⟩ ⟨e, he, hkey, hinc⟩
      have hy := incident_right_lt (hin e he) hinc
      refine ⟨comp y, ⟨hy, rfl⟩, ?_⟩
      by_cases hc : comp x = comp y
      · rw [hc]
      have hp : pivot < e.key := lt_of_not_ge fun hp ↦
        hc ((comp_eq x y hx hy).mpr (.single ⟨e, he, hp, hinc⟩))
      refine .single ⟨⟨comp e.left, comp e.right, e.key⟩, mem_contractComponents_edges.mpr
        ⟨e, List.mem_filter.mpr ⟨he, by simpa using hp⟩, ?_, rfl⟩, hkey, ?_⟩ <;>
        rcases hinc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hc
      · exact Ne.symm hc
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩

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
    constructor <;> simp only [List.range'_zero, List.foldl_nil, getD_replicate] <;> simp
  | succ k ih =>
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.zero_add,
      Nat.one_mul]
    have spec := ih (Nat.le_of_succ_le hk)
    generalize (List.range' 0 k).foldl (compactStep labels color)
      (0, Array.replicate labels.size none) = st at spec ⊢
    obtain ⟨hsize, hmem, hlt, hinj, honto⟩ := spec
    unfold compactStep
    split
    · rename_i hc
      rw [beq_iff_eq] at hc
      refine ⟨by simp [hsize], fun v ↦ ?_, ?_, ?_, ?_⟩ <;> simp only [getD_set!]
      · by_cases hv : k = v
        · subst hv
          simp [hsize, Nat.lt_of_succ_le hk, hc]
        · simp only [hv, false_and, ite_false, hmem v]
          omega
      · grind
      · grind
      · grind
    · rename_i hc
      rw [beq_iff_eq] at hc
      refine ⟨hsize, fun v ↦ ?_, hlt, hinj, honto⟩
      rw [hmem v]
      by_cases hv : v = k
      · simp only [hv, hc, and_false]
      · simp [Nat.lt_succ_iff, Nat.le_iff_lt_or_eq, hv]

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
  have hlow (e : IndexedEdge α) (he : e ∈ low) : e.left < g.vertexCount ∧ e.right < g.vertexCount :=
    hin e (List.mem_filter.mp he).1
  obtain ⟨hlsize, _, _, _, heq⟩ := forest_adjacency_labels hlow
  have ht : g.target < g.vertexCount := by
    rcases Relation.ReflTransGen.cases_tail hconn with h | ⟨_, _, e, he, _, hinc⟩
    · exact h ▸ hs
    · exact incident_right_lt (hin e he) hinc
  have hst := (heq g.source g.target hs).mpr (by rwa [lowRel_eq])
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
  generalize hkept : low.filterMap _ = kept
  have mem_kept (e' : IndexedEdge α) : e' ∈ kept ↔ ∃ e ∈ low, ∃ u v,
      remap.getD e.left none = some u ∧ remap.getD e.right none = some v ∧ e' = ⟨u, v, e.key⟩ := by
    rw [← hkept, List.mem_filterMap]
    constructor
    · rintro ⟨e, he, h⟩
      split at h <;> grind
    · rintro ⟨e, he, u, v, hl, hr, rfl⟩
      exact ⟨e, he, by rw [hl, hr]⟩
  refine ⟨⟨hlt _ _ his, hlt _ _ hit, fun e' he' ↦ ?_, fun hne h ↦ hne (hinj _ _ _ his (h ▸ hit))⟩,
    fun b ↦ ?_⟩
  · obtain ⟨e, _, u, v, hl, hr, rfl⟩ := (mem_kept e').mp he'
    exact ⟨hlt _ _ hl, hlt _ _ hr⟩
  have hsub : Relation.ReflTransGen (JoinedAtMost g.edges b) g.source g.target ↔
      Relation.ReflTransGen (JoinedAtMost low b) g.source g.target := by
    have hmin : JoinedAtMost low b = JoinedAtMost g.edges (min b pivot) := by
      funext u v
      simp only [JoinedAtMost, low, List.mem_filter, decide_eq_true_eq, le_min_iff]
      grind
    rw [hmin]
    refine ⟨fun h ↦ ?_, joinedAtMost_mono (min_le_left _ _)⟩
    rcases le_total b pivot with hb | hb
    · rwa [min_eq_left hb]
    · rwa [min_eq_right hb]
  rw [hsub]
  refine reachable_iff_of_simulation (S := fun x X ↦ remap.getD x none = some X)
    (by grind) (fun x y X hx hy ↦ hinj x y X hx hy ▸ .refl) ?_ ?_ his hit
  · rintro X Y ⟨e', he', hkey, hinc⟩
    obtain ⟨e, he, u, v, hl, hr, rfl⟩ := (mem_kept e').mp he'
    rcases hinc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨e.left, e.right, hl, hr, e, he, hkey, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨e.right, e.left, hr, hl, e, he, hkey, Or.inr ⟨rfl, rfl⟩⟩
  · rintro x y X hX ⟨e, he, hkey, hinc⟩
    obtain ⟨hx, hxc⟩ := (hmem x).mp ⟨X, hX⟩
    obtain ⟨Y, hY⟩ := (hmem y).mpr ⟨incident_right_lt (hlow e he) hinc,
      ((heq x y hx).mpr (.single ⟨e, he, hinc⟩)).symm.trans hxc⟩
    refine ⟨Y, hY, .single ?_⟩
    rcases hinc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, (mem_kept _).mpr ⟨e, he, X, Y, hX, hY, rfl⟩, hkey, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, (mem_kept _).mpr ⟨e, he, Y, X, hY, hX, rfl⟩, hkey, Or.inr ⟨rfl, rfl⟩⟩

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
  have hkeep := reduceRound_keeps_iff g (g.edges.filter (fun e ↦ decide (e.key ≤ pivot)))
    (fun e he ↦ hin e (List.mem_filter.mp he).1) hs
  rw [lowRel_eq] at hkeep
  dsimp only [child, reduceRound]
  split
  · exact keepComponent_reachable_iff g pivot hin hs (hkeep.mp ‹_›)
  · obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ :=
      contractComponents_reachable_iff g pivot hin hs ht fun h ↦ ‹¬_› (hkeep.mpr h)
    exact ⟨⟨h1, h2, h3, fun _ ↦ h4⟩, h5⟩

/-! ### The selected cutoff is least

When the source, target and edge endpoints are in range and the source and target differ,
any key returned by `search` is the least joining threshold. The result for a returned key
does not require distinct keys or a guarantee that the shrink guard succeeds: the reductions
preserve threshold reachability whenever search continues.
-/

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
  | zero => simp [search]
  | succ fuel ih =>
    intro g hin hs ht hne x h
    rcases hedges : g.edges with _ | ⟨e, _ | ⟨e₂, rest⟩⟩
    · simp [search, hedges] at h
    · simp only [search, hedges, TimeM.ret_pure] at h
      split at h
      · rename_i hc
        obtain rfl := Option.some.inj h
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
        exact ⟨.single ⟨e, List.mem_singleton_self e, le_rfl, hc⟩,
          fun b hb ↦ single_edge_bound hne hb⟩
      · cases h
    · simp only [search, hedges, TimeM.ret_bind] at h
      split at h
      · simp at h
      · rename_i pivot _
        simp only [filterComparisons, TimeM.ret_bind] at h
        rw [← hedges] at h ⊢
        split at h
        · obtain ⟨⟨hcs, hct, hce, hcne⟩, hreach⟩ := reduceRound_reachable_iff g pivot hin hs ht
          simpa only [hreach] using ih _ hce hcs hct (hcne hne) x h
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
      obtain rfl := List.mem_singleton.mp he'
      grind [incident]
  exact (key t h).resolve_left hne.symm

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
    rcases hedges : g.edges with _ | ⟨e, _ | ⟨e₂, rest⟩⟩
    · rcases Relation.ReflTransGen.cases_tail (hedges ▸ hb) with h | ⟨_, _, e', he', _⟩
      · exact absurd h.symm hne
      · cases he'
    · refine ⟨e.key, ?_⟩
      simp only [search, hedges, TimeM.ret_pure]
      refine ite_eq_left ?_
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact single_edge_joins (hedges ▸ hb) hne
    · have hm : 2 ≤ g.edges.length := by simp [hedges]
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

/-- For linearly ordered keys, the counted search returns `(x, path)` exactly when the source
and target are distinct, both they and all edge endpoints are in range, `search` with fuel one
more than the edge count returns `x`, and traversal on edges of key at most `x` returns `path`. -/
private theorem bottleneckPathCounted_eq_some {α : Type*} [LinearOrder α] {g : SearchState α}
    {x : α} {path : List Nat} : (bottleneckPathCounted g).ret = some (x, path) ↔
      (g.source ≠ g.target ∧ g.source < g.vertexCount ∧ g.target < g.vertexCount ∧
        ∀ e ∈ g.edges, e.left < g.vertexCount ∧ e.right < g.vertexCount) ∧
      (search (g.edges.length + 1) g).ret = some x ∧
      pathAtCutoff g (g.edges.filter fun e ↦ decide (e.key ≤ x)) = some path := by
  unfold bottleneckPathCounted
  split
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true] at h
    simp only [TimeM.ret_pure, reduceCtorEq, false_iff]
    grind
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true] at h
    rw [TimeM.ret_bind]
    cases (search (g.edges.length + 1) g).ret with
    | none => simp
    | some y =>
      simp only [TimeM.ret_bind, filterComparisons, TimeM.ret_pure]
      split <;> grind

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
  obtain ⟨⟨hne, hs, ht, hin⟩, hsearch, hpath⟩ := bottleneckPathCounted_eq_some.mp h
  obtain ⟨h1, h2, h3⟩ := pathAtCutoff_sound g _ hpath
  refine ⟨h1, h2, h3.imp fun u v ⟨e, he, hinc⟩ ↦ ?_, search_sound _ g hin hs ht hne _ hsearch⟩
  simp only [List.mem_filter, decide_eq_true_eq] at he
  exact ⟨e, he.1, he.2, hinc⟩

/-! ### The final traversal recovers a path

During one exploration every labelled vertex has a predecessor chain to the start through
labelled vertices, of length at most the number of labelled vertices. Setting the predecessor
of a newly labelled vertex never changes such a chain, which only visits labelled vertices.
-/

/-- Following stored predecessors from `w` through labelled vertices reaches `s` within `k`
steps of `recover`. -/
private def GoodChain (parents label : Array Nat) (s : Nat) : Nat → Nat → Prop
  | 0, _ => False
  | k + 1, w => label.getD w 0 ≠ 0 ∧ (w = s ∨ (parents.getD w parents.size < parents.size ∧
      GoodChain parents label s k (parents.getD w parents.size)))

private theorem goodChain_mono {parents label : Array Nat} {s : Nat} :
    ∀ {k k' w : Nat}, k ≤ k' → GoodChain parents label s k w → GoodChain parents label s k' w
  | 0, _, _, _, h => h.elim
  | _ + 1, _ + 1, _, hk, ⟨hw, h⟩ =>
    ⟨hw, h.imp_right fun ⟨hp, hc⟩ ↦ ⟨hp, goodChain_mono (Nat.le_of_succ_le_succ hk) hc⟩⟩

private theorem goodChain_set {parents label : Array Nat} {s v u c : Nat}
    (hv : label.getD v 0 = 0) : ∀ {k w : Nat}, GoodChain parents label s k w →
      GoodChain (parents.set! v u) (label.set! v c) s k w
  | 0, _, h => h.elim
  | k + 1, w, ⟨hw, h⟩ => by
    have hwv : ¬v = w := fun h ↦ hw (h ▸ hv)
    simp only [GoodChain, getD_set!, Array.size_set!, hwv, false_and, ite_false]
    exact ⟨hw, h.imp_right fun ⟨hp, hc⟩ ↦ ⟨hp, goodChain_set hv hc⟩⟩

private theorem recover_of_goodChain {parents label : Array Nat} {s : Nat} :
    ∀ {k w : Nat} (acc : List Nat), GoodChain parents label s k w →
      ∃ path, recover parents s k w acc = some path
  | 0, _, _, h => h.elim
  | k + 1, w, acc, ⟨_, h⟩ => by
    simp only [recover]
    split
    · exact ⟨_, rfl⟩
    · obtain ⟨hp, hc⟩ := h.resolve_left (by simp_all)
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
      obtain ⟨h1, h2, h3⟩ := hinv
      have hv : v < n := hns v List.mem_cons_self
      have hcount := unlabeledCount_set (h1 ▸ hv) h0 hc
      have hle := unlabeledCount_le f.label
      have hbound : n - unlabeledCount (f.label.set! v c) = n - unlabeledCount f.label + 1 := by
        omega
      refine ih _ _ (fun w hw ↦ hns w (List.mem_cons_of_mem _ hw)) ?_
        ⟨by simpa using h1, by simpa using h2, fun w hw ↦ ?_⟩
      · simp only [getD_set!]
        grind
      dsimp only at hw ⊢
      rw [hbound]
      by_cases hvw : v = w
      · subst hvw
        refine ⟨hw, Or.inr ?_⟩
        rw [Array.size_set!, getD_set!, ite_eq_left ⟨rfl, h2 ▸ hv⟩]
        exact ⟨h2 ▸ h1 ▸ lt_size_of_getD_ne_zero hu, goodChain_set h0 (h3 u hu)⟩
      · rw [getD_set!, ite_eq_right (fun h ↦ hvw h.1)] at hw
        exact goodChain_mono (Nat.le_succ _) (goodChain_set h0 (h3 w hw))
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
      have spec := fold_discover_spec (u := u) hc (adj.getD u []) todo f
        fun v hv ↦ hinv.label_size ▸ hrange u v hv
      have chain := fold_discover_chain (s := s) hc (adj.getD u []) todo f
        (fun v hv ↦ hrange u v hv) (htodo u List.mem_cons_self) hinv
      simp only [explore]
      generalize (adj.getD u []).foldl (discover c u) (todo, f) = r at spec chain ⊢
      refine ih r.1 r.2 (fun w hw ↦ ?_) chain
      have := spec.pushed w hw
      have := spec.frame w
      have := htodo w
      grind

private theorem unlabeledCount_replicate (n : Nat) : unlabeledCount (Array.replicate n 0) = n := by
  unfold unlabeledCount
  rw [Finset.filter_true_of_mem fun v _ ↦ getD_replicate n v, Array.size_replicate,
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
  have hs' : g.source < (Array.replicate g.vertexCount 0).size := by simpa using hs
  have hzero := unlabeledCount_set hs' (getD_replicate _ _) one_ne_zero
  rw [unlabeledCount_replicate] at hzero
  let f0 : Forest := ⟨(Array.replicate g.vertexCount 0).set! g.source 1,
    Array.replicate g.vertexCount g.vertexCount, 1⟩
  have hlab0 (w : Nat) : f0.label.getD w 0 = if g.source = w then 1 else 0 := by
    simp only [f0, getD_set!, getD_replicate, hs', and_true]
  have spec := explore_spec (s := g.source) hrange one_ne_zero g.vertexCount [g.source] f0
    (by simp [f0, hsize]) (by simp [hlab0])
    (fun v hv ↦ by
      obtain rfl : g.source = v := by simpa [hlab0] using hv
      exact .refl)
    (by simp [hlab0, eq_comm]) (by simp only [List.length_singleton, f0]; omega)
  have chain := explore_chain (s := g.source) one_ne_zero hrange g.vertexCount [g.source] f0
    (by simp [hlab0]) ⟨by simp [f0, hsize], by simp [f0, hsize], fun w hw ↦ by
      obtain rfl : g.source = w := by simpa [hlab0] using hw
      rw [hsize, show g.vertexCount - unlabeledCount f0.label = 0 + 1 by simp only [f0]; omega]
      exact ⟨hw, Or.inl rfl⟩⟩
  unfold pathAtCutoff
  change ∃ path, recover
    (explore (adjacency g.vertexCount low) 1 g.vertexCount [g.source] f0).parent
    g.source g.vertexCount g.target [] = some path
  generalize explore (adjacency g.vertexCount low) 1 g.vertexCount [g.source] f0 = f at spec chain
  have one (w : Nat) : f.label.getD w 0 = 0 ∨ f.label.getD w 0 = 1 := by
    have := spec.frame w
    rw [hlab0] at this
    grind
  have reach (v : Nat)
      (h : Relation.ReflTransGen (fun a b ↦ ∃ e ∈ low, incident e a b) g.source v) :
      f.label.getD v 0 = 1 := by
    induction h with
    | refl =>
      have := spec.frame g.source
      simp only [hlab0] at this
      grind
    | tail _ hbc ih =>
      exact (one _).resolve_left (spec.closed _ ih _ ((adjacency_linked_iff hin _ _).mpr hbc))
  have hgood := chain.chain g.target (by simp [reach _ hreach])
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
  obtain ⟨path, hpath⟩ := pathAtCutoff_complete g _
    (fun e he ↦ hin e (List.mem_filter.mp he).1) hs
    (by rw [lowRel_eq]; exact (search_sound _ g hin hs ht hne x hx).1)
  exact ⟨x, path, bottleneckPathCounted_eq_some.mpr ⟨⟨hne, hs, ht, hin⟩, hx, hpath⟩⟩

/-! ### Original weights through the tie-breaking wrapper -/

theorem mem_indexedEdges {α : Type*} {xs : List (IndexedEdge α)}
    {e' : IndexedEdge (α ×ₗ Nat)} (h : e' ∈ indexedEdges xs) :
    ∃ e ∈ xs, ∃ i, e'.left = e.left ∧ e'.right = e.right ∧ e'.key = toLex (e.key, i) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact ⟨p.1, List.fst_mem_of_mem_zipIdx hp, p.2, rfl, rfl, rfl⟩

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
  exact h.elim le_of_lt fun h ↦ h.1.le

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
  exact ⟨_, hmem, Prod.Lex.toLex_le_toLex.mpr (hkey.lt_or_eq.imp_right fun h ↦ ⟨h, hi.le⟩), hinc⟩

theorem bottleneckPathRefined_eq {α : Type*} [LinearOrder α] (g : SearchState α)
    (hst : g.source ≠ g.target) :
    bottleneckPathRefined g =
      (bottleneckPath ⟨g.vertexCount, indexedEdges g.edges, g.source, g.target⟩).map
        fun x ↦ (((ofLex x.1).1 : WithBot α), x.2) := by
  unfold bottleneckPathRefined
  rw [ite_eq_right hst]
  cases bottleneckPath ⟨g.vertexCount, indexedEdges g.edges, g.source, g.target⟩ <;> rfl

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
      exact hl ▸ hr ▸ hin e he
    rw [bottleneckPathRefined_eq g hst, Option.isSome_map]
    refine ⟨⟨fun hsome ↦ Or.inr ?_, fun hcase ↦ ?_⟩, fun w path h ↦ ?_⟩
    · obtain ⟨⟨κ, p⟩, hb⟩ := Option.isSome_iff_exists.mp hsome
      exact ⟨_, indexed_reach_weight (bottleneckPathCounted_sound _ hb).2.2.2.1⟩
    · obtain ⟨b, hb⟩ := hcase.resolve_left hst
      obtain ⟨κ, p, hκ⟩ := bottleneckPathCounted_complete
        ⟨g.vertexCount, indexedEdges g.edges, g.source, g.target⟩ hin' hs ht hst
        (indexedEdges_keys_nodup g.edges 0) (weight_reach_indexed hb)
      exact Option.isSome_iff_exists.mpr ⟨_, hκ⟩
    · obtain ⟨⟨κ, p⟩, hb, h⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      obtain ⟨h1, h2, h3, _, hmin⟩ := bottleneckPathCounted_sound _ hb
      refine ⟨h1, h2, h3.imp ?_, fun b hb' ↦ ?_⟩
      · rintro u v ⟨e', he', hkey, hinc⟩
        obtain ⟨e, he, i, hl, hr, hk⟩ := mem_indexedEdges he'
        exact ⟨e, he, WithBot.coe_le_coe.mpr (fst_le_of_toLex_le (hk ▸ hkey)),
          incident_congr hl hr hinc⟩
      · exact WithBot.coe_le_coe.mpr
          (Prod.Lex.monotone_fst _ _ (hmin _ (weight_reach_indexed hb')))

/-! ### Recovered vertex lists are simple

`recover` follows the one stored predecessor of each vertex and stops at the first visit of the
source. If the walk met a vertex a second time, it would repeat the same vertices, none of them
the source, until the fuel ran out. Every list it returns from an empty suffix therefore has
distinct entries, for every predecessor array: no search invariant on the array is needed.
-/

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

/-- Every vertex list returned by the final traversal has distinct entries. -/
private theorem pathAtCutoff_nodup {α : Type*} (g : SearchState α) (low : List (IndexedEdge α))
    {path : List Nat} (h : pathAtCutoff g low = some path) : path.Nodup :=
  recover_nodup g.vertexCount List.nodup_nil (by simp) (List.isChain_singleton _) h

/- **The counted executable returns a simple path.** A vertex list returned by
`bottleneckPathCounted` has distinct entries. -/
theorem bottleneckPathCounted_path_nodup {α : Type*} [LinearOrder α] (g : SearchState α)
    {cutoff : α} {path : List Nat} (h : (bottleneckPathCounted g).ret = some (cutoff, path)) :
    path.Nodup :=
  pathAtCutoff_nodup g _ (bottleneckPathCounted_eq_some.mp h).2.2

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
    obtain ⟨⟨κ, p⟩, hb, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_, rfl⟩ := Prod.mk.inj h
    exact bottleneckPathCounted_path_nodup _ hb

end Cslib.Algorithms.Lean.BottleneckSearch
