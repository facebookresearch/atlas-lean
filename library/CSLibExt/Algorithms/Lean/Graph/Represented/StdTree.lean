/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Represented.BreadthFirstSearch
public import CSLibExt.Algorithms.Lean.Graph.Represented.DepthFirstSearch
public import CSLibExt.Algorithms.Lean.Graph.Represented.Graph
public import Std.Data.ExtTreeMap
public import Std.Data.ExtTreeSet
import Mathlib.Tactic

/-!
# Executable represented graphs on Std extensional trees

This module represents vertex sets by `Std.ExtTreeSet`s and adjacency maps by
`Std.ExtTreeMap`s. Choice returns the least element of a nonempty set (and
`default` on the empty set), the stored keys and edges are lists carried by
the map, and the fueled runs use fuel counted from those lists. Theorems
identify the fueled runs with the abstract searches under the hypotheses
stated in each theorem, so the abstract correctness results apply to them.

The raw runs themselves take no proofs, which matters at the edges of the
model.  `treeDFSRun` accepts arbitrary source and target values, while its
correctness theorems require the source to be a vertex of the abstract
graph; on the empty graph, a source equal to the target still comes back
`reachable`.  `treeBFSRun` accepts absent, mixed, and empty source sets,
while its correctness theorems require every source to be a vertex, a
condition the empty set satisfies.  The docstrings on the two runs spell
out what happens outside those conditions, and `StdTreeTests` pins the
values down.

Equality of the extensional tree types is equality of entries, which is what
the searches' represented emptiness tests need. Vertices carry
`[Ord V] [Std.TransOrd V] [Std.LawfulEqOrd V]`, with `DecidableEq V` only
where depth-first search compares vertices and `Inhabited V` where the total
choice operation needs a default.

No running-time, depth, or complexity theorem is proved here. Choice,
intersection, and difference are defined through element lists rather than
the corresponding `Std` operations, and their specifications are the
membership and minimum statements proved below; nothing here compares their
cost with the `Std` operations.

## References

* [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`, locale
  `Pair_Graph_Specs`; theory `DFS`, function `DFS`, `DFS_correct_1` and `DFS_correct_2`; theory
  `BFS_2`, locale `BFS`, including the `expand_tree` and `next_frontier` assumptions, and
  `BFS_correct_1`, `BFS_correct_2` and `BFS_correct_3`)][abdulaziz2025graphtraversalafp], for
  the abstract specifications and searches these trees implement, through `Basic`,
  `DepthFirstSearch` and `BreadthFirstSearch`.

The `Std` extensional-tree instances are derived here: least-element choice, the set and map
operations, the two frontier operations, fuel counted from the stored keys and neighbourhoods,
and the equalities with the abstract searches. Executable correctness then follows from those
equalities; the raw runs' behavior outside the correctness conditions is also a fact about the
runs defined here, not about the source.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.RepresentedGraph

/-- Vertex sets are `Std` extensional tree sets. -/
abbrev TreeVertexSet (V : Type*) [Ord V] := Std.ExtTreeSet V

/-- Adjacency maps are `Std` extensional tree maps to tree sets of vertices. -/
abbrev TreeAdjMap (V : Type*) [Ord V] :=
  Std.ExtTreeMap V (TreeVertexSet V)

/-! ## Choice and the binary set operations

Choice, intersection, and difference get definitions through element lists.
Insertion, erasure, containment, and union come from `Std` as they are. -/

section TreeSetOperations

variable {V : Type*} [Ord V] [Std.TransOrd V] {s t : TreeVertexSet V}
  {x y : V}

/-- Filter a tree set by folding `insert` over its element list, keeping
exactly the elements that satisfy the predicate (`tree_mem_filter`). This is
not `Std.ExtTreeSet.filter`, and no cost comparison with that operation is
proved. -/
def treeSetFilter (p : V → Bool) (s : TreeVertexSet V) : TreeVertexSet V :=
  s.toList.foldl (fun r y => if p y then r.insert y else r) ∅

/-- Intersection of tree sets, through `treeSetFilter`. -/
def treeSetInter (s t : TreeVertexSet V) : TreeVertexSet V :=
  treeSetFilter t.contains s

/-- Difference of tree sets, through `treeSetFilter`. -/
def treeSetDiff (s t : TreeVertexSet V) : TreeVertexSet V :=
  treeSetFilter (fun x => !t.contains x) s

/-- Computable choice: the head of the element list, or `default` when the
list is empty. `treeSel_eq_minD` proves that this equals `Std`'s `minD`, so
on a nonempty set it is the least element. -/
def treeSel [Inhabited V] (s : TreeVertexSet V) : V :=
  s.toList.headD default

/-- `treeSel` equals `Std`'s `minD` with the same default. -/
theorem treeSel_eq_minD [Inhabited V] : treeSel s = s.minD default := by
  rw [Std.ExtTreeSet.minD_eq_headD_toList]; rfl

/-- Choice lands in the set it chooses from.  This is
`SetChooseData.choose`, and it needs no invariant, because there are no
malformed tree sets. -/
theorem treeSel_mem [Inhabited V] (h : s ≠ ∅) : treeSel s ∈ s := by
  rw [treeSel_eq_minD]
  exact Std.ExtTreeSet.minD_mem h

/-- Choice on the empty tree set is `default`. -/
theorem treeSel_empty [Inhabited V] :
    treeSel (∅ : TreeVertexSet V) = default := rfl

variable [Std.LawfulEqOrd V]

private theorem tree_mem_insert : x ∈ s.insert y ↔ x = y ∨ x ∈ s := by
  rw [Std.ExtTreeSet.mem_insert, Std.compare_eq_iff_eq]
  exact or_congr eq_comm Iff.rfl

private theorem tree_mem_erase : x ∈ s.erase y ↔ x ∈ s ∧ x ≠ y := by
  simp only [Std.ExtTreeSet.mem_erase, Std.compare_eq_iff_eq, ne_eq]
  constructor
  · rintro ⟨h, hmem⟩; exact ⟨hmem, fun hxy => h hxy.symm⟩
  · rintro ⟨hmem, h⟩; exact ⟨fun hyx => h hyx.symm, hmem⟩

private theorem mem_foldl_filter (p : V → Bool) (l : List V)
    (s : TreeVertexSet V) :
    x ∈ l.foldl (fun r y => if p y then r.insert y else r) s ↔
      x ∈ s ∨ (x ∈ l ∧ p x = true) := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
      simp only [List.foldl_cons, ih, List.mem_cons]
      by_cases hp : p a = true
      · simp only [hp, ↓reduceIte, tree_mem_insert]
        constructor
        · rintro ((rfl | hs) | ⟨hl, hpx⟩)
          · exact Or.inr ⟨Or.inl rfl, hp⟩
          · exact Or.inl hs
          · exact Or.inr ⟨Or.inr hl, hpx⟩
        · rintro (hs | ⟨rfl | hl, hpx⟩)
          · exact Or.inl (Or.inr hs)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨hl, hpx⟩
      · have hp' : p a = false := Bool.eq_false_of_ne_true hp
        simp only [hp', Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro (hs | ⟨hl, hpx⟩)
          · exact Or.inl hs
          · exact Or.inr ⟨Or.inr hl, hpx⟩
        · rintro (hs | ⟨rfl | hl, hpx⟩)
          · exact Or.inl hs
          · rw [hp'] at hpx; cases hpx
          · exact Or.inr ⟨hl, hpx⟩

/-- Membership in a filtered tree set. -/
theorem tree_mem_filter {p : V → Bool} :
    x ∈ treeSetFilter p s ↔ x ∈ s ∧ p x = true := by
  simp [treeSetFilter, mem_foldl_filter]

/-- Membership in an intersection. -/
theorem tree_mem_inter : x ∈ treeSetInter s t ↔ x ∈ s ∧ x ∈ t := by
  simp [treeSetInter, tree_mem_filter, Std.ExtTreeSet.contains_iff_mem]

/-- Membership in a difference. -/
theorem tree_mem_diff : x ∈ treeSetDiff s t ↔ x ∈ s ∧ x ∉ t := by
  rw [treeSetDiff, tree_mem_filter]
  refine and_congr_right fun _ => ?_
  by_cases h : x ∈ t
  · have hc : t.contains x = true := Std.ExtTreeSet.contains_iff_mem.mpr h
    simp [hc, h]
  · have hc : t.contains x = false :=
      Bool.eq_false_of_ne_true
        (fun hc => h (Std.ExtTreeSet.contains_iff_mem.mp hc))
    simp [hc, h]

end TreeSetOperations

/-! ## The data structures

The graph interface needs an ordering and a default vertex; it doesn't need
decidable equality, and neither do the binary set operations beside it.
Every representation invariant in this section is `True`, so no extra
invariant is left for a caller to maintain. -/

section TreeData

variable {V : Type*} [Ord V] [Std.TransOrd V] [Std.LawfulEqOrd V]

/-- Tree sets satisfy the basic set specification, with the abstraction
being plain membership in the tree. -/
def treeSetData (V : Type*) [Ord V] [Std.TransOrd V] [Std.LawfulEqOrd V] :
    SetData V (TreeVertexSet V) where
  empty := ∅
  insert x s := s.insert x
  delete x s := s.erase x
  isin s x := s.contains x
  tSet s := {x | x ∈ s}
  invar _ := True
  set_empty := by ext x; simp
  set_isin := fun _ => Std.ExtTreeSet.contains_iff_mem
  set_insert := by
    intro s x _
    ext y
    simp only [Set.mem_ofPred_eq, tree_mem_insert, Set.mem_union,
      Set.mem_singleton_iff, eq_comm]
  set_delete := by
    intro s x _
    ext y
    simp only [Set.mem_ofPred_eq, tree_mem_erase, Set.mem_sdiff,
      Set.mem_singleton_iff]
  invar_empty := trivial
  invar_insert := fun _ => trivial
  invar_delete := fun _ => trivial

/-- Tree sets with computable choice: `sel` is the least element. -/
def treeSetChooseData (V : Type*) [Ord V] [Std.TransOrd V]
    [Std.LawfulEqOrd V] [Inhabited V] : SetChooseData V (TreeVertexSet V) where
  toSetData := treeSetData V
  sel := treeSel
  choose := by
    intro s hs
    exact Std.ExtTreeSet.contains_iff_mem.mpr (treeSel_mem hs)

/-- The `Set2` operations on the same tree sets the graph uses. Union is
`Std`'s; intersection and difference go through `treeSetFilter`. -/
def treeSet2Ops (V : Type*) [Ord V] [Std.TransOrd V] [Std.LawfulEqOrd V] :
    Set2Ops V (TreeVertexSet V) (treeSetData V) where
  union s t := s ∪ t
  inter s t := treeSetInter s t
  diff s t := treeSetDiff s t
  set_union := by intro s t _ _; ext x; simp [treeSetData ]
  set_inter := by intro s t _ _; ext x; simp [treeSetData, tree_mem_inter]
  set_diff := by intro s t _ _; ext x; simp [treeSetData, tree_mem_diff]
  invar_union := fun _ _ => trivial
  invar_inter := fun _ _ => trivial
  invar_diff := fun _ _ => trivial

/-- The standalone `Set2` bundle, for a caller who wants it rather
than operations beside a graph. -/
def treeSet2Data (V : Type*) [Ord V] [Std.TransOrd V] [Std.LawfulEqOrd V] :
    Set2Data V (TreeVertexSet V) where
  toSetData := treeSetData V
  ops := treeSet2Ops V

/-- Extensional tree maps satisfy the map specification.  This is where
the function instance's work was trivial and the tree's isn't quite: the
pointwise update and delete fields need `Std`'s lookup lemmas, with
`compare k k' ≠ .eq` translated back into logical inequality. -/
def treeMapData (K β : Type*) [Ord K] [Std.TransOrd K]
    [Std.LawfulEqOrd K] : MapData K β (Std.ExtTreeMap K β) where
  empty := ∅
  update k v m := m.insert k v
  delete k m := m.erase k
  lookup m k := m.get? k
  invar _ := True
  lookup_empty := by intro k; simp
  lookup_update := by
    intro m k v _
    refine ⟨by simp, ?_⟩
    intro k' hne
    have hcmp : compare k k' ≠ .eq := by
      simp only [ne_eq, Std.compare_eq_iff_eq]; exact fun h => hne h.symm
    simp [Std.ExtTreeMap.getElem?_insert, hcmp]
  lookup_delete := by
    intro m k _
    refine ⟨by simp, ?_⟩
    intro k' hne
    have hcmp : compare k k' ≠ .eq := by
      simp only [ne_eq, Std.compare_eq_iff_eq]; exact fun h => hne h.symm
    simp [Std.ExtTreeMap.getElem?_erase, hcmp]
  invar_empty := trivial
  invar_update := fun _ => trivial
  invar_delete := fun _ => trivial

/-- The executable adjacency-map graph: a tree map whose neighbourhoods
carry computable choice, and nothing else. -/
def treePairGraph (V : Type*) [Ord V] [Std.TransOrd V] [Std.LawfulEqOrd V]
    [Inhabited V] :
    PairGraphData V (TreeAdjMap V) (TreeVertexSet V) where
  adjmap := treeMapData V (TreeVertexSet V)
  vset := treeSetChooseData V

/-- The abstraction of a tree set is the set of its elements. -/
theorem treeSetData_tSet (s : TreeVertexSet V) :
    (treeSetData V).tSet s = {x | x ∈ s} := rfl

/-- A tree set abstracts to a finite set, witnessed by its element list. -/
theorem tree_tSet_finite (s : TreeVertexSet V) : {x | x ∈ s}.Finite := by
  have h : {x | x ∈ s} = {x | x ∈ s.toList} := by
    ext x; simp
  rw [h]; exact s.toList.finite_toSet

end TreeData

/-! ## Tree graphs, their keys, and a vertex bound

A function can't enumerate its stored keys, which is why finite keys stay
a hypothesis for function graphs. A tree map can, so the
finiteness conditions in both contexts close by themselves here, and the
same key and neighbour lists give the fuel bounds further down. -/

section TreeGraph

variable {V : Type*} [Ord V] [Std.TransOrd V] [Std.LawfulEqOrd V]
  [Inhabited V] {G : TreeAdjMap V} {u v : V}

/-- The stored neighbourhood of `u`, or the empty tree set. -/
def treeNeighb (G : TreeAdjMap V) (u : V) : TreeVertexSet V :=
  (G.get? u).getD ∅

omit [Std.LawfulEqOrd V] [Inhabited V] in
/-- A key the map does not store has the empty neighbourhood. -/
theorem treeNeighb_of_none (h : G.get? u = none) : treeNeighb G u = ∅ := by
  unfold treeNeighb; rw [h]; rfl

omit [Std.LawfulEqOrd V] [Inhabited V] in
/-- A stored key's neighbourhood is the stored tree set. -/
theorem treeNeighb_of_some {s : TreeVertexSet V} (h : G.get? u = some s) :
    treeNeighb G u = s := by
  unfold treeNeighb; rw [h]; rfl

/-- The graph interface's neighbourhood is `treeNeighb`. -/
theorem treePairGraph_neighb :
    (treePairGraph V).neighb G u = treeNeighb G u := rfl

/-- The graph interface's set abstraction is the set of tree elements. -/
theorem treePairGraph_tSet (s : TreeVertexSet V) :
    (treePairGraph V).vset.tSet s = {x | x ∈ s} := rfl

/-- Every tree graph is well formed. -/
theorem treePairGraph_graphInv : (treePairGraph V).graphInv G :=
  ⟨trivial, fun _ _ _ => trivial⟩

/-- Every represented vertex set is finite. -/
theorem treePairGraph_finiteVSets : (treePairGraph V).finiteVSets :=
  fun s => tree_tSet_finite s

/-- An abstract edge is membership in the stored neighbourhood, with a
missing key read as the empty neighbourhood. -/
theorem treePairGraph_mem_digraphAbs :
    (u, v) ∈ (treePairGraph V).digraphAbs G ↔ v ∈ treeNeighb G u := by
  change (treeNeighb G u).contains v = true ↔ v ∈ treeNeighb G u
  exact Std.ExtTreeSet.contains_iff_mem

/-- The abstract neighbourhood of a vertex is its stored tree set. -/
theorem treePairGraph_neighbourhood (u : V) :
    neighbourhood ((treePairGraph V).digraphAbs G) u =
      {v | v ∈ treeNeighb G u} := by
  ext v
  simp [neighbourhood, treePairGraph_mem_digraphAbs]

/-- Every abstract neighbourhood of a tree graph is finite. -/
theorem treePairGraph_neighbourhood_finite (u : V) :
    (neighbourhood ((treePairGraph V).digraphAbs G) u).Finite := by
  rw [treePairGraph_neighbourhood]
  exact tree_tSet_finite _

omit [Inhabited V] in
/-- Membership in the map's key list is exactly having a stored
neighbourhood.  The keys are data here, not a finiteness hypothesis. -/
theorem treeGraph_mem_keys_iff :
    u ∈ G.keys ↔ G.get? u ≠ none := by
  change u ∈ G.keys ↔ G[u]? ≠ none
  rw [Std.ExtTreeMap.mem_keys, Std.ExtTreeMap.mem_iff_isSome_getElem?]
  cases G[u]? <;> simp

/-- Finitely many vertices have stored neighbourhoods — they're
`G.keys`, so this is a fact rather than a hypothesis. -/
theorem treePairGraph_finiteGraph : (treePairGraph V).finiteGraph G := by
  have h : {v | (treePairGraph V).adjmap.lookup G v ≠ none} =
      {v | v ∈ G.keys} := by
    ext v
    exact treeGraph_mem_keys_iff.symm
  change {v | (treePairGraph V).adjmap.lookup G v ≠ none}.Finite
  rw [h]; exact G.keys.finite_toSet

/-- The stored edges, as an inspectable list in key order. -/
def treeGraphEdges (G : TreeAdjMap V) : List (V × V) :=
  G.toList.flatMap fun p => p.2.toList.map fun v => (p.1, v)

/-- The edge list is the abstract graph, so a caller can inspect a graph
and trust what they see. -/
theorem treeGraph_mem_edges_iff {e : V × V} :
    e ∈ treeGraphEdges G ↔ e ∈ (treePairGraph V).digraphAbs G := by
  obtain ⟨u, v⟩ := e
  rw [treePairGraph_mem_digraphAbs]
  simp only [treeGraphEdges, List.mem_flatMap, List.mem_map,
    Std.ExtTreeSet.mem_toList]
  constructor
  · rintro ⟨⟨a, s⟩, hmem, w, hw, hpair⟩
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    have hget : G.get? a = some s := by
      have := (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).mp hmem
      exact this
    rw [treeNeighb_of_some hget]; exact hw
  · intro hv
    cases hget : G.get? u with
    | none =>
        rw [treeNeighb_of_none hget] at hv; exact absurd hv (by simp)
    | some s =>
        refine ⟨(u, s), ?_, v, ?_, rfl⟩
        · rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
          exact hget
        · rwa [treeNeighb_of_some hget] at hv

/-- Every key and every stored neighbour, with repetitions.  Its length
is the computable bound the fueled runs use. -/
def treeGraphVertexList (G : TreeAdjMap V) : List V :=
  G.keys ++ G.toList.flatMap fun p => p.2.toList

/-- Every abstract vertex is a key or a stored neighbour. -/
theorem treeGraph_dVs_subset_vertexList :
    dVs ((treePairGraph V).digraphAbs G) ⊆
      {x | x ∈ treeGraphVertexList G} := by
  intro x hx
  obtain ⟨w, h | h⟩ := hx
  · -- `x` is a key.
    rw [treePairGraph_mem_digraphAbs] at h
    refine List.mem_append_left _ ?_
    rw [treeGraph_mem_keys_iff]
    cases hget : G.get? x with
    | none => rw [treeNeighb_of_none hget] at h; simp at h
    | some s => simp
  · -- `x` is a stored neighbour of `w`.
    rw [treePairGraph_mem_digraphAbs] at h
    refine List.mem_append_right _ ?_
    cases hget : G.get? w with
    | none => rw [treeNeighb_of_none hget] at h; simp at h
    | some s =>
        simp only [List.mem_flatMap, Std.ExtTreeSet.mem_toList]
        exact ⟨(w, s),
          Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hget,
          by rwa [treeNeighb_of_some hget] at h⟩

/-- The abstract vertices of a tree graph form a finite set. -/
theorem treeGraph_finite_dVs :
    (dVs ((treePairGraph V).digraphAbs G)).Finite :=
  (treeGraphVertexList G).finite_toSet |>.subset
    treeGraph_dVs_subset_vertexList

/-- A computable bound on the number of abstract vertices: stored keys
plus stored neighbour occurrences. -/
def treeGraphVertexBound (G : TreeAdjMap V) : ℕ :=
  (treeGraphVertexList G).length

/-- Build a graph from adjacency lists.  A later key replaces an earlier
neighbourhood for the same key. -/
def treeGraphOfAdjList (l : List (V × List V)) : TreeAdjMap V :=
  l.foldl (fun G p => G.insert p.1 (Std.ExtTreeSet.ofList p.2)) ∅

/-- Build a graph by inserting edges one at a time. -/
def treeGraphOfEdges (l : List (V × V)) : TreeAdjMap V :=
  l.foldl (fun G e => G.insert e.1 ((treeNeighb G e.1).insert e.2)) ∅

omit [Inhabited V] in
/-- Inserting a neighbourhood at a key makes it that key's neighbourhood. -/
theorem treeNeighb_insert_self (s : TreeVertexSet V) :
    treeNeighb (G.insert u s) u = s := by
  unfold treeNeighb
  have h : (G.insert u s).get? u = some s := by simp
  rw [h]; rfl

omit [Inhabited V] in
/-- Inserting at one key leaves the neighbourhood of a different key unchanged. -/
theorem treeNeighb_insert_of_ne {u' : V} (h : u' ≠ u) (s : TreeVertexSet V) :
    treeNeighb (G.insert u s) u' = treeNeighb G u' := by
  unfold treeNeighb
  have hcmp : compare u u' ≠ .eq := by
    simp only [ne_eq, Std.compare_eq_iff_eq]; exact fun hh => h hh.symm
  have hg : (G.insert u s).get? u' = G.get? u' := by
    change (G.insert u s)[u']? = G[u']?
    rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right hcmp]
  rw [hg]

omit [Inhabited V] in
private theorem mem_treeNeighb_foldl_edges (l : List (V × V))
    (G : TreeAdjMap V) :
    v ∈ treeNeighb (l.foldl
        (fun G e => G.insert e.1 ((treeNeighb G e.1).insert e.2)) G) u ↔
      v ∈ treeNeighb G u ∨ (u, v) ∈ l := by
  induction l generalizing G with
  | nil => simp
  | cons e l ih =>
      obtain ⟨a, b⟩ := e
      simp only [List.foldl_cons, ih, List.mem_cons, Prod.mk.injEq]
      by_cases hu : u = a
      · subst hu
        rw [treeNeighb_insert_self]
        simp
        tauto
      · rw [treeNeighb_insert_of_ne hu]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | ⟨h1, -⟩ | h)
          · exact Or.inl h
          · exact absurd h1 hu
          · exact Or.inr h

/-- The abstract graph built from an edge list has exactly those edges. -/
theorem treeGraphOfEdges_mem_digraphAbs {l : List (V × V)} :
    (u, v) ∈ (treePairGraph V).digraphAbs (treeGraphOfEdges l) ↔
      (u, v) ∈ l := by
  rw [treePairGraph_mem_digraphAbs, treeGraphOfEdges,
    mem_treeNeighb_foldl_edges]
  simp [treeNeighb]

/-- Adding an edge to a tree graph inserts exactly that edge into the
abstract graph, with no invariant left to discharge. -/
theorem treePairGraph_digraph_abs_insert :
    (treePairGraph V).digraphAbs ((treePairGraph V).addEdge G u v) =
      insert (u, v) ((treePairGraph V).digraphAbs G) :=
  (treePairGraph V).digraph_abs_insert treePairGraph_graphInv

/-- A tree graph's abstract graph is always finite.  For the function
instance this needed a finite-keys hypothesis; here the keys are a list
the map carries, so there's nothing to assume. -/
theorem treePairGraph_digraphAbs_finite :
    ((treePairGraph V).digraphAbs G).Finite :=
  (treePairGraph V).digraphAbs_finite treePairGraph_graphInv
    treePairGraph_finiteGraph treePairGraph_finiteVSets

omit [Std.LawfulEqOrd V] [Inhabited V] in
/-- The vertex bound is the number of stored keys plus the sum of the stored
neighbourhood sizes, counting a shared neighbour once per predecessor. -/
theorem treeGraphVertexBound_eq :
    treeGraphVertexBound G =
      G.keys.length + (G.toList.map fun p => p.2.size).sum := by
  simp [treeGraphVertexBound, treeGraphVertexList,
    Std.ExtTreeSet.length_toList]

/-- The computable bound really bounds the abstract vertices.  This is
the bridge between a list length the program counts and the
`Set.ncard` in the abstract measures. -/
theorem treeGraph_ncard_dVs_le :
    (dVs ((treePairGraph V).digraphAbs G)).ncard ≤
      treeGraphVertexBound G := by
  classical
  refine le_trans
    (Set.ncard_le_ncard treeGraph_dVs_subset_vertexList
      (treeGraphVertexList G).finite_toSet) ?_
  have h : {x | x ∈ treeGraphVertexList G} =
      ((treeGraphVertexList G).toFinset : Set V) := by
    ext x; simp
  rw [h, Set.ncard_coe_finset]
  exact (treeGraphVertexList G).toFinset_card_le

/-- Removing any set of vertices cannot raise the vertex count above the bound. -/
theorem treeGraph_ncard_dVs_diff_le (s : Set V) :
    (dVs ((treePairGraph V).digraphAbs G) \ s).ncard ≤
      treeGraphVertexBound G :=
  le_trans (Set.ncard_le_ncard Set.sdiff_subset treeGraph_finite_dVs)
    treeGraph_ncard_dVs_le

end TreeGraph

/-! ## Breadth-first search's two operations

The abstract interface takes `expand_tree` and `next_frontier` as fields.
These are the tree versions: expanding the DAG folds insertion at the
frontier keys over the old map. All four specification fields hold for
arbitrary inputs. -/

section TreeBFSOperations

variable {V : Type*} [Ord V] [Std.TransOrd V] {G tree : TreeAdjMap V}
  {frontier vis : TreeVertexSet V} {u v : V}

private theorem mem_foldl_union (l : List V) (f : V → TreeVertexSet V)
    (s : TreeVertexSet V) :
    v ∈ l.foldl (fun r u => r ∪ f u) s ↔
      v ∈ s ∨ ∃ u ∈ l, v ∈ f u := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
      simp only [List.foldl_cons, ih, List.mem_cons,
        Std.ExtTreeSet.mem_union_iff]
      constructor
      · rintro ((h | h) | ⟨u, hu, hv⟩)
        · exact Or.inl h
        · exact Or.inr ⟨a, Or.inl rfl, h⟩
        · exact Or.inr ⟨u, Or.inr hu, hv⟩
      · rintro (h | ⟨u, rfl | hu, hv⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr hv)
        · exact Or.inr ⟨u, hu, hv⟩

variable [Std.LawfulEqOrd V]

private theorem get?_foldl_insert (l : List V) (f : V → TreeVertexSet V)
    (m : TreeAdjMap V) :
    (u ∈ l → (l.foldl (fun m u => m.insert u (f u)) m).get? u = some (f u)) ∧
      (u ∉ l →
        (l.foldl (fun m u => m.insert u (f u)) m).get? u = m.get? u) := by
  induction l generalizing m with
  | nil => exact ⟨fun h => absurd h (by simp), fun _ => rfl⟩
  | cons a l ih =>
      simp only [List.foldl_cons, List.mem_cons]
      constructor
      · rintro (rfl | hl)
        · by_cases h : u ∈ l
          · exact (ih _).1 h
          · rw [(ih _).2 h]; simp
        · exact (ih _).1 hl
      · intro h
        have hu : u ≠ a := fun hh => h (Or.inl hh)
        have hl : u ∉ l := fun hh => h (Or.inr hh)
        rw [(ih _).2 hl]
        have hcmp : compare a u ≠ .eq := by
          simp only [ne_eq, Std.compare_eq_iff_eq]
          exact fun hh => hu hh.symm
        change (m.insert a (f a))[u]? = m[u]?
        rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right hcmp]

/-- The concrete next frontier: every stored neighbour of the frontier,
minus everything already discovered. -/
def treeNextFrontier (G : TreeAdjMap V) (frontier vis : TreeVertexSet V) :
    TreeVertexSet V :=
  treeSetDiff (frontier.toList.foldl (fun r u => r ∪ treeNeighb G u) ∅) vis

/-- The concrete tree expansion.  Each frontier key gets its old
neighbourhood union its undiscovered neighbours in `G`, and keys outside
the frontier keep their old value exactly, including `none`.  The fold
reads the old DAG throughout, so the order of the frontier can't matter. -/
def treeExpandTree (G tree : TreeAdjMap V) (frontier vis : TreeVertexSet V) :
    TreeAdjMap V :=
  frontier.toList.foldl
    (fun m u => m.insert u
      (treeNeighb tree u ∪ treeSetDiff (treeNeighb G u) vis)) tree

/-- Membership in the next frontier, without any abstraction layer. -/
theorem mem_treeNextFrontier :
    v ∈ treeNextFrontier G frontier vis ↔
      (∃ u ∈ frontier, v ∈ treeNeighb G u) ∧ v ∉ vis := by
  simp [treeNextFrontier, tree_mem_diff, mem_foldl_union]

/-- What expansion stores at a key, frontier or not. -/
theorem treeExpandTree_get? :
    (treeExpandTree G tree frontier vis).get? u =
      if u ∈ frontier then
        some (treeNeighb tree u ∪ treeSetDiff (treeNeighb G u) vis)
      else tree.get? u := by
  unfold treeExpandTree
  by_cases h : u ∈ frontier
  · have hl : u ∈ frontier.toList := Std.ExtTreeSet.mem_toList.mpr h
    rw [(get?_foldl_insert _ _ _).1 hl]; simp [h]
  · have hl : u ∉ frontier.toList :=
      fun hl => h (Std.ExtTreeSet.mem_toList.mp hl)
    rw [(get?_foldl_insert _ _ _).2 hl]; simp [h]

/-- The neighbourhood that expansion leaves at a key: the old neighbourhood
union the undiscovered graph neighbours at a frontier key, and the old
neighbourhood elsewhere. -/
theorem treeNeighb_treeExpandTree :
    treeNeighb (treeExpandTree G tree frontier vis) u =
      if u ∈ frontier then
        treeNeighb tree u ∪ treeSetDiff (treeNeighb G u) vis
      else treeNeighb tree u := by
  by_cases h : u ∈ frontier
  · have hg : (treeExpandTree G tree frontier vis).get? u =
        some (treeNeighb tree u ∪ treeSetDiff (treeNeighb G u) vis) := by
      rw [treeExpandTree_get?]; simp [h]
    rw [treeNeighb_of_some hg]
    simp [h]
  · have hg : (treeExpandTree G tree frontier vis).get? u = tree.get? u := by
      rw [treeExpandTree_get?]; simp [h]
    unfold treeNeighb
    rw [hg]
    simp [h]

variable [Inhabited V]

/-- The first BFS specification field, unconditional here. -/
theorem treeExpandTree_invar :
    (treePairGraph V).graphInv (treeExpandTree G tree frontier vis) :=
  treePairGraph_graphInv

/-- The second BFS specification field: expansion adds exactly the
frontier's edges to undiscovered neighbours, and keeps every old edge.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`, locale `BFS`,
the `expand_tree` assumptions)][abdulaziz2025graphtraversalafp]; the `Std` tree implementation
and its proof are derived here. -/
theorem treeExpandTree_abs :
    (treePairGraph V).digraphAbs (treeExpandTree G tree frontier vis) =
      (treePairGraph V).digraphAbs tree ∪
        {e | e.1 ∈ (treePairGraph V).vset.tSet frontier ∧
          e.2 ∈ neighbourhood ((treePairGraph V).digraphAbs G) e.1 \
            (treePairGraph V).vset.tSet vis} := by
  ext ⟨u, v⟩
  rw [treePairGraph_mem_digraphAbs, treeNeighb_treeExpandTree]
  by_cases h : u ∈ frontier
  · simp only [h, ite_true, Std.ExtTreeSet.mem_union_iff, tree_mem_diff,
      Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff]
    rw [treePairGraph_mem_digraphAbs]
    simp only [treePairGraph_tSet, Set.mem_ofPred_eq,
      treePairGraph_neighbourhood]
    tauto
  · simp only [h, ite_false, Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff]
    rw [treePairGraph_mem_digraphAbs]
    simp only [treePairGraph_tSet, Set.mem_ofPred_eq,
      treePairGraph_neighbourhood]
    constructor
    · intro hv; exact Or.inl hv
    · rintro (hv | ⟨hu, -⟩)
      · exact hv
      · exact absurd hu h

/-- The third BFS specification field. -/
theorem treeNextFrontier_invar :
    (treePairGraph V).vset.invar (treeNextFrontier G frontier vis) :=
  trivial

/-- The fourth BFS specification field: the next frontier abstracts to
the union of the frontier's abstract neighbourhoods, minus the
discovered set.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`, locale `BFS`,
the `next_frontier` assumptions)][abdulaziz2025graphtraversalafp]; the `Std` tree implementation
and its proof are derived here. -/
theorem treeNextFrontier_abs :
    (treePairGraph V).vset.tSet (treeNextFrontier G frontier vis) =
      (⋃ u ∈ (treePairGraph V).vset.tSet frontier,
        neighbourhood ((treePairGraph V).digraphAbs G) u) \
          (treePairGraph V).vset.tSet vis := by
  ext v
  simp only [treePairGraph_tSet, Set.mem_ofPred_eq, Set.mem_sdiff,
    Set.mem_iUnion, treePairGraph_neighbourhood, mem_treeNextFrontier]
  constructor
  · rintro ⟨⟨u, hu, hv⟩, hvis⟩
    exact ⟨⟨u, hu, hv⟩, hvis⟩
  · rintro ⟨⟨u, hu, hv⟩, hvis⟩
    exact ⟨⟨u, hu, hv⟩, hvis⟩

end TreeBFSOperations

/-! ## Contexts

Data comes first and hypotheses after, as in the abstract files.  That
split earns its keep here: the executable runs take the data, so they need
no proofs, while the contexts carry what little is left to assume. -/

section TreeContexts

variable {V : Type*} [Ord V] [Std.TransOrd V] [Std.LawfulEqOrd V]
  [DecidableEq V] [Inhabited V]

/-- DFS data on a tree graph, for arbitrary `s` and `t` and with no
hypotheses. -/
def treeDFSData (G : TreeAdjMap V) (s t : V) :
    DFSData V (TreeAdjMap V) (TreeVertexSet V) where
  P := treePairGraph V
  set2 := treeSet2Ops V
  G := G
  s := s
  t := t

/-- A tree DFS context.  The only hypothesis left is that the source is a
vertex. -/
def treeDFSContext (G : TreeAdjMap V) (s t : V)
    (hs : s ∈ dVs ((treePairGraph V).digraphAbs G)) :
    DFSContext V (TreeAdjMap V) (TreeVertexSet V) where
  toDFSData := treeDFSData G s t
  graphInv := treePairGraph_graphInv
  finiteGraph := treePairGraph_finiteGraph
  finiteVSets := treePairGraph_finiteVSets
  s_mem := hs

/-- BFS data on a tree graph, for an arbitrary source set and with the
two operations implemented. -/
def treeBFSData (G : TreeAdjMap V) (srcs : TreeVertexSet V) :
    BFSData V (TreeAdjMap V) (TreeVertexSet V) where
  P := treePairGraph V
  set2 := treeSet2Ops V
  G := G
  srcs := srcs
  expand_tree := treeExpandTree G
  next_frontier := treeNextFrontier G
  expand_tree_invar := fun _ _ _ _ => treeExpandTree_invar
  expand_tree_abs := fun _ _ _ _ => treeExpandTree_abs
  next_frontier_invar := fun _ _ _ => treeNextFrontier_invar
  next_frontier_abs := fun _ _ _ => treeNextFrontier_abs

/-- A tree BFS context.  Sources among the vertices are the only
hypothesis the types don't supply, and empty sources meet it.  The
abstract context derives finite neighbourhoods from the graph invariant
and finite vertex sets, so neither fact needs an argument here. -/
def treeBFSContext (G : TreeAdjMap V) (srcs : TreeVertexSet V)
    (hsrcs : {x | x ∈ srcs} ⊆ dVs ((treePairGraph V).digraphAbs G)) :
    BFSContext V (TreeAdjMap V) (TreeVertexSet V) where
  toBFSData := treeBFSData G srcs
  graph_inv := treePairGraph_graphInv
  finite_graph := treePairGraph_finiteGraph
  finite_vsets := treePairGraph_finiteVSets
  srcs_subset := hsrcs
  srcs_invar := trivial

end TreeContexts

/-! ## Running depth-first search

`dfsFuel_terminates` says fuel above the length potential
`2 * (unseen vertices) + stack length` reaches a return branch, for any
well-formed state.  Replacing the unseen count by the vertex bound gives
fuel a program can compute, and well-formedness is automatic for tree sets. -/

section TreeDFSRuns

variable {V : Type*} [Ord V] [Std.TransOrd V] [Std.LawfulEqOrd V]
  [DecidableEq V] [Inhabited V] {G : TreeAdjMap V} {s t : V}
  {σ : DFSState V (TreeVertexSet V)}

/-- Computable DFS fuel for a state: twice the vertex bound, plus the
stack length, plus one. -/
def treeDFSFuel (G : TreeAdjMap V) (σ : DFSState V (TreeVertexSet V)) : ℕ :=
  2 * treeGraphVertexBound G + σ.stack.length + 1

/-- The executable DFS run from an arbitrary state.  This is
`DFSData.dfsFuel` itself, not a second algorithm, and it checks no source
condition.  The source matters for the initial state and the invariants,
but once `σ` is supplied the transitions consult the graph, the
target, and `σ`, not `s`.  The equality and correctness theorems
below are the ones that need
`s ∈ dVs ((treePairGraph V).digraphAbs G)`, because they go through a
`DFSContext`. -/
def treeDFSRunState (G : TreeAdjMap V) (s t : V)
    (σ : DFSState V (TreeVertexSet V)) : DFSState V (TreeVertexSet V) :=
  (treeDFSData G s t).dfsFuel (treeDFSFuel G σ) σ

/-- The executable DFS run from the initial state, for arbitrary `s` and
`t`.

Correctness needs `s ∈ dVs ((treePairGraph V).digraphAbs G)`; the target
needs no condition.  That distinction is visible here, because the
initial stack is `[s]` and the initial seen set is `{s}` whether or not
an edge touches `s`.  If `s = t`, the first unit of fuel sees the target
on top of the stack and returns `reachable` with that stack and seen set,
even when `G` is empty.  Abstract reachability and a singleton walk both
require `s` to be a vertex, so such an answer has no abstract correctness
meaning.  If `s` is absent and `s ≠ t`, its neighbourhood is empty —
missing and stored-empty keys look the same — so the run pops `s` and
returns `notReachable` with an empty stack and seen set `{s}`.  From the
initial state the fuel is `2 * treeGraphVertexBound G + 2`, hence at
least two even when the bound is zero, and both cases above have the fuel
they need. -/
def treeDFSRun (G : TreeAdjMap V) (s t : V) :
    DFSState V (TreeVertexSet V) :=
  treeDFSRunState G s t (treeDFSData G s t).initialState

/-- Under the source condition that forms the context, the executable run
reaches a return branch, with the matching return value, from every
state. -/
theorem treeDFSRunState_terminal
    (hs : s ∈ dVs ((treePairGraph V).digraphAbs G)) :
    (treeDFSContext G s t hs).dfsTerminal (treeDFSRunState G s t σ) := by
  apply (treeDFSContext G s t hs).dfsFuel_terminates _ trivial
  have hmeasure : (treeDFSContext G s t hs).dfsMeasure σ =
      2 * (dVs ((treePairGraph V).digraphAbs G) \
        (treePairGraph V).vset.tSet σ.seen).ncard + σ.stack.length := rfl
  rw [hmeasure]
  unfold treeDFSFuel
  have h := treeGraph_ncard_dVs_diff_le
    (G := G) ((treePairGraph V).vset.tSet σ.seen)
  omega

/-- The fueled `Std` depth-first run is the abstract `dfs`, from every state,
provided the source is a vertex so that the context exists. Well-formedness
is automatic for tree sets, which is why no state invariant appears. -/
theorem treeDFSRunState_eq_dfs
    (hs : s ∈ dVs ((treePairGraph V).digraphAbs G)) :
    treeDFSRunState G s t σ = (treeDFSContext G s t hs).dfs σ :=
  ((treeDFSContext G s t hs).dfs_eq_dfsFuel_of_dfsTerminal trivial
    (treeDFSRunState_terminal hs)).symm

/-- The initial-state form, which is what the correctness theorems use. -/
theorem treeDFSRun_eq_dfs
    (hs : s ∈ dVs ((treePairGraph V).digraphAbs G)) :
    treeDFSRun G s t =
      (treeDFSContext G s t hs).dfs (treeDFSContext G s t hs).initialState :=
  treeDFSRunState_eq_dfs hs

end TreeDFSRuns

/-! ## Running breadth-first search

The breadth-first argument goes through the public theorems:
`bfs_current_empty` says the measure-fueled run finishes under
well-formedness and the subset invariant, the measure plus one is at most the
computable fuel here, and `bfsFuel_eq_of_le_of_current_empty` says that fuel
beyond an empty frontier returns the same state. -/

section TreeBFSRuns

variable {V : Type*} [Ord V] [Std.TransOrd V] [Std.LawfulEqOrd V]
  [Inhabited V] {G : TreeAdjMap V} {srcs : TreeVertexSet V}
  {β : BFSState (TreeAdjMap V) (TreeVertexSet V)}
  {hsrcs : {x | x ∈ srcs} ⊆ dVs ((treePairGraph V).digraphAbs G)}

/-- Computable BFS fuel: the vertex bound plus two. -/
def treeBFSFuel (G : TreeAdjMap V) : ℕ :=
  treeGraphVertexBound G + 2

/-- The executable BFS run from an arbitrary state, with
`treeGraphVertexBound G + 2` units of fuel.  It checks no source
condition.  The sources matter for the initial state and the invariants,
but once `β` is supplied the transitions consult the graph and `β`,
not `srcs`; the equality theorem below instead goes through a
context, where every source is a vertex, and it assumes the subset
invariant that ties those sources to `β`. -/
def treeBFSRunState (G : TreeAdjMap V) (srcs : TreeVertexSet V)
    (β : BFSState (TreeAdjMap V) (TreeVertexSet V)) :
    BFSState (TreeAdjMap V) (TreeVertexSet V) :=
  (treeBFSData G srcs).bfsFuel (treeBFSFuel G) β

/-- The executable BFS run from the initial state, for an arbitrary source
set: absent, mixed, and empty sources all evaluate.

Correctness needs
`{x | x ∈ srcs} ⊆ dVs ((treePairGraph V).digraphAbs G)`.  Empty sources
satisfy that condition; absent ones don't, even though the run handles
them in a definite way.  The initial frontier is exactly `srcs`, with
nothing visited and an empty parent map.  When `srcs` is empty, the loop
test stops the run before any step, so it returns that initial state.
Otherwise the fuel, `treeGraphVertexBound G + 2` and therefore at least
two, always covers the first step.  That step unions the whole frontier
into `visited`, inserts every supplied source as a key of `parents`, and
makes the undiscovered graph neighbours of the frontier the new current
set.  An absent source has an empty neighbourhood, whether its key is
missing or stored empty, so it discovers nothing and contributes no edge
to the abstract parents DAG; it still ends up visited, and it remains a
parent-map key with an empty neighbourhood.

The graph-only fuel is enough in the mixed case too.  Absent sources all
leave the frontier in the first step, every later nonempty frontier
consists of previously undiscovered abstract vertices, and the vertex
bound is at least the number of those vertices.  The run therefore ends
with an empty current set.  Its visited set holds the supplied sources
together with every vertex reachable from a supplied source that is
itself a vertex, and no abstract parent edge leaves an absent source.
Under the subset condition above, `BFSContext.iterate_initialState`
gives the sharper description of the `k`-th iterate: its parent edges
are exactly the graph edges whose source has finite source distance,
whose destination is one farther away, and whose destination distance
is at most `k`.  An edge between unreachable vertices satisfies
`⊤ = ⊤ + 1`, but the bound on the destination keeps it out. -/
def treeBFSRun (G : TreeAdjMap V) (srcs : TreeVertexSet V) :
    BFSState (TreeAdjMap V) (TreeVertexSet V) :=
  treeBFSRunState G srcs (treeBFSData G srcs).initialState

/-- Well-formedness holds at every BFS state over trees: the invariants
are `True` and the represented sets are finite by construction.  Only the
subset invariant remains a real condition. -/
theorem treeBFS_invar_well_formed :
    (treeBFSContext G srcs hsrcs).invar_well_formed β :=
  ⟨trivial, trivial, treePairGraph_graphInv, tree_tSet_finite _,
    tree_tSet_finite _⟩

private theorem treeBFSMeasure_add_one_le :
    (treeBFSContext G srcs hsrcs).bfsMeasure β + 1 ≤ treeBFSFuel G := by
  have hmeasure : (treeBFSContext G srcs hsrcs).bfsMeasure β =
      (dVs ((treePairGraph V).digraphAbs G) \
        (treeBFSContext G srcs hsrcs).discovered β).ncard +
        (if β.current = (∅ : TreeVertexSet V) then 0 else 1) := rfl
  rw [hmeasure]
  unfold treeBFSFuel
  have h := treeGraph_ncard_dVs_diff_le
    (G := G) ((treeBFSContext G srcs hsrcs).discovered β)
  by_cases hc : β.current = (∅ : TreeVertexSet V) <;> simp [hc] <;> omega

/-- The fueled `Std` run is the abstract measure-fueled `bfs`, from every
state satisfying the subset invariant, in a context whose sources are
vertices (empty sources included).  The proof goes through that
invariant, and no equality is claimed without it. -/
theorem treeBFSRunState_eq_bfs
    (hS : (treeBFSContext G srcs hsrcs).invar_subsets β) :
    treeBFSRunState G srcs β = (treeBFSContext G srcs hsrcs).bfs β := by
  set C := treeBFSContext G srcs hsrcs
  have hcur : (C.bfsFuel (C.bfsMeasure β + 1) β).current =
      C.P.vset.empty :=
    C.bfs_current_empty treeBFS_invar_well_formed hS
  have := C.bfsFuel_eq_of_le_of_current_empty hcur
    (treeBFSMeasure_add_one_le (G := G) (srcs := srcs) (β := β)
      (hsrcs := hsrcs))
  exact this

/-- From the initial state, the executable run is `bfs`, provided every
source is a vertex.  Empty sources are included. -/
theorem treeBFSRun_eq_bfs :
    treeBFSRun G srcs =
      (treeBFSContext G srcs hsrcs).bfs
        (treeBFSContext G srcs hsrcs).initialState :=
  treeBFSRunState_eq_bfs
    ((treeBFSContext G srcs hsrcs).invar_subsets_iterate 0)

/-- Under the context's source condition, the executable run ends with an
empty frontier.  Empty sources are included; `treeBFSRun` describes the
absent and mixed cases, which this theorem doesn't cover. -/
theorem treeBFSRun_current_empty
    (hsrcs : {x | x ∈ srcs} ⊆ dVs ((treePairGraph V).digraphAbs G)) :
    (treeBFSRun G srcs).current = ∅ := by
  rw [treeBFSRun_eq_bfs (hsrcs := hsrcs)]
  exact (treeBFSContext G srcs hsrcs).bfs_initialState_current_empty

end TreeBFSRuns

/-! ## Correctness for the executable runs

Each statement rewrites along an equality from the sections above and
applies the corresponding abstract theorem. -/

section TreeCorrectness

variable {V : Type*} [Ord V] [Std.TransOrd V] [Std.LawfulEqOrd V]
  [DecidableEq V] [Inhabited V] {G : TreeAdjMap V}

/-- A `notReachable` answer from the executable depth-first run rules out a
walk with distinct vertices from source to target, provided the source is a
vertex of the abstract graph.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`DFS_correct_1`)][abdulaziz2025graphtraversalafp]; the executable `Std` run and its equality
with the abstract search are derived here. -/
theorem treeDFSRun_correct_notReachable {s t : V}
    (hs : s ∈ dVs ((treePairGraph V).digraphAbs G))
    (hret : (treeDFSRun G s t).ret = .notReachable) :
    ¬ ∃ p, p.Nodup ∧ VWalkBet ((treePairGraph V).digraphAbs G) s p t := by
  rw [treeDFSRun_eq_dfs hs] at hret
  exact (treeDFSContext G s t hs).dfs_correct_notReachable hret

/-- On success, the reversed final stack of the executable depth-first run
is a walk from source to target, provided the source is a vertex of the
abstract graph.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`DFS_correct_2`)][abdulaziz2025graphtraversalafp]; the executable `Std` run and its equality
with the abstract search are derived here. -/
theorem treeDFSRun_correct_reachable {s t : V}
    (hs : s ∈ dVs ((treePairGraph V).digraphAbs G))
    (hret : (treeDFSRun G s t).ret = .reachable) :
    VWalkBet ((treePairGraph V).digraphAbs G) s
      (treeDFSRun G s t).stack.reverse t := by
  rw [treeDFSRun_eq_dfs hs] at hret ⊢
  exact (treeDFSContext G s t hs).dfs_correct_reachable hret

/-- The executable depth-first run succeeds exactly when a walk with distinct
vertices from source to target exists, provided the source is a vertex.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`, `DFS_correct_1`
and `DFS_correct_2`)][abdulaziz2025graphtraversalafp]; the equivalence and the executable `Std`
run and its equality with the abstract search are derived here. -/
theorem treeDFSRun_reachable_iff_exists_distinct_walk {s t : V}
    (hs : s ∈ dVs ((treePairGraph V).digraphAbs G)) :
    (treeDFSRun G s t).ret = .reachable ↔
      ∃ p, p.Nodup ∧ VWalkBet ((treePairGraph V).digraphAbs G) s p t := by
  rw [treeDFSRun_eq_dfs hs]
  exact (treeDFSContext G s t hs).dfs_reachable_iff_exists_distinct_walk

end TreeCorrectness

section TreeBFSCorrectness

variable {V : Type*} [Ord V] [Std.TransOrd V] [Std.LawfulEqOrd V]
  [Inhabited V] {G : TreeAdjMap V} {srcs : TreeVertexSet V}

/-- A vertex missing from the visited set of the executable breadth-first
run has no walk from a source, provided every source is a vertex.  The
hypothesis `hu` names the source in question, so no separate nonemptiness
argument is needed.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`BFS_correct_1`)][abdulaziz2025graphtraversalafp]; the executable `Std` run and its equality
with the abstract search are derived here. -/
theorem treeBFSRun_correct_unvisited {u t : V}
    (hsrcs : {x | x ∈ srcs} ⊆ dVs ((treePairGraph V).digraphAbs G))
    (hu : u ∈ srcs)
    (ht : t ∉ (treeBFSRun G srcs).visited) :
    ¬ ∃ p, VWalkBet ((treePairGraph V).digraphAbs G) u p t := by
  have ht' : t ∉ (treeBFSContext G srcs hsrcs).tSet
      ((treeBFSContext G srcs hsrcs).bfs
        (treeBFSContext G srcs hsrcs).initialState).visited := by
    rw [← treeBFSRun_eq_bfs (hsrcs := hsrcs)]
    exact ht
  exact (treeBFSContext G srcs hsrcs).bfs_correct_unvisited hu ht'

/-- A visited non-source has the same `distanceSet` distance from the
sources in the final parents DAG as in the graph, provided every source
is a vertex.  This identifies a specification distance; the run does not
return a distance value.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`BFS_correct_2`)][abdulaziz2025graphtraversalafp]; the executable `Std` run and its equality
with the abstract search are derived here. -/
theorem treeBFSRun_correct_distance {t : V}
    (hsrcs : {x | x ∈ srcs} ⊆ dVs ((treePairGraph V).digraphAbs G))
    (ht : t ∈ (treeBFSRun G srcs).visited) (htsrc : t ∉ srcs) :
    distanceSet ((treePairGraph V).digraphAbs G) {x | x ∈ srcs} t =
      distanceSet ((treePairGraph V).digraphAbs (treeBFSRun G srcs).parents)
        {x | x ∈ srcs} t := by
  have ht' : t ∈ (treeBFSContext G srcs hsrcs).tSet
        ((treeBFSContext G srcs hsrcs).bfs
          (treeBFSContext G srcs hsrcs).initialState).visited \
      (treeBFSContext G srcs hsrcs).sources := by
    rw [← treeBFSRun_eq_bfs (hsrcs := hsrcs)]
    exact ⟨ht, htsrc⟩
  have h := (treeBFSContext G srcs hsrcs).bfs_correct_distance ht'
  rwa [← treeBFSRun_eq_bfs (hsrcs := hsrcs)] at h

/-- Every walk in the final parents DAG from a source attains the graph's
`distanceSet` distance of its endpoint, provided every source is a
vertex.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`BFS_correct_3`)][abdulaziz2025graphtraversalafp]; the executable `Std` run and its equality
with the abstract search are derived here. -/
theorem treeBFSRun_correct_shortest {u v : V} {p : List V}
    (hsrcs : {x | x ∈ srcs} ⊆ dVs ((treePairGraph V).digraphAbs G))
    (hu : u ∈ srcs)
    (hp : VWalkBet
      ((treePairGraph V).digraphAbs (treeBFSRun G srcs).parents) u p v) :
    ((p.length - 1 : ℕ) : ℕ∞) =
      distanceSet ((treePairGraph V).digraphAbs G) {x | x ∈ srcs} v := by
  have hp' : VWalkBet ((treeBFSContext G srcs hsrcs).dag
        ((treeBFSContext G srcs hsrcs).bfs
          (treeBFSContext G srcs hsrcs).initialState)) u p v := by
    rw [← treeBFSRun_eq_bfs (hsrcs := hsrcs)]
    exact hp
  exact (treeBFSContext G srcs hsrcs).bfs_correct_shortest hu hp'

end TreeBFSCorrectness

end Cslib.Algorithms.Lean.RepresentedGraph
