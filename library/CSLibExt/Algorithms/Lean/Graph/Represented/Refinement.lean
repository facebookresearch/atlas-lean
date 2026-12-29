/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Represented.Concrete
public import CSLibExt.Algorithms.Lean.Graph.Represented.StdTree
import Mathlib.Tactic

/-!
# Data refinement for represented graph searches

This module relates implementations of the set, map, and graph interfaces by
their abstractions, and transfers the two searches across representations.
Two values are related when both are well formed and their abstractions
agree; carrying the invariants in the relation, rather than assuming them
separately at every use, is what makes the operation rules compose.

Graphs need two relations. `AdjMapRel` relates stored neighbourhoods at every
key, so it can transfer finiteness of the stored keys. `GraphRel` identifies
only the abstract graphs, which is weaker: one adjacency map may store an
empty neighbourhood where another stores nothing. The searches need nothing
stronger than equality of the abstract graph, with one qualification for
depth-first choice. Breadth-first states transfer through a step, any amount
of fuel, and the whole run; depth-first states transfer at stack level only
under compatible choice, while the depth-first answer transfers without it.
The final section instantiates these statements for `Finset` and `Std` tree
graphs built from one edge list. No complexity bound is proved here.

## References

* [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`, locale
  `Pair_Graph_Specs`; theory `DFS`, locale `DFS` and function `DFS`; theory `BFS_2`, locale
  `BFS` and function `BFS`)][abdulaziz2025graphtraversalafp], for the abstract interfaces and
  searches this module relates, through `Basic`, `DepthFirstSearch` and `BreadthFirstSearch`.

The relations themselves are derived here. `SetRel`, `MapRel`, `AdjMapRel`, `GraphRel`, the
search-state relations, compatible choice for depth-first stacks, every transfer theorem, and
the edge-list instantiations for `Finset` and `Std` trees have no corresponding declaration
credited to the entry.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.RepresentedGraph

section DataRefinement

/-- Two represented sets refine each other: both are well formed, and
they represent the same mathematical set. -/
def SetRel {α S T : Type*} (D : SetData α S) (E : SetData α T)
    (s : S) (t : T) : Prop :=
  D.invar s ∧ E.invar t ∧ D.tSet s = E.tSet t

/-- Two represented maps refine each other relative to a relation on
values: both are well formed, and lookups agree key by key, including
which keys are missing.  The value relation is what lets this one
definition serve plain maps (`R` is equality) and adjacency maps (`R`
is `SetRel` on neighbourhoods). -/
def MapRel {K A B M N : Type*} (R : A → B → Prop)
    (D : MapData K A M) (E : MapData K B N) (m : M) (n : N) : Prop :=
  D.invar m ∧ E.invar n ∧ ∀ k, Option.Rel R (D.lookup m k) (E.lookup n k)

/-- The strong graph relation: stored neighbourhoods are related at
every key, so the two maps store exactly the same keys. -/
def AdjMapRel {V A S A' S' : Type*} (P : PairGraphData V A S)
    (Q : PairGraphData V A' S') (G : A) (H : A') : Prop :=
  MapRel (SetRel P.vset.toSetData Q.vset.toSetData) P.adjmap Q.adjmap G H

/-- The observational graph relation: both graphs are well formed and
they have the same abstract graph.  Nothing is claimed about stored
keys, which is why this is the relation the searches transfer across. -/
def GraphRel {V A S A' S' : Type*} (P : PairGraphData V A S)
    (Q : PairGraphData V A' S') (G : A) (H : A') : Prop :=
  P.graphInv G ∧ Q.graphInv H ∧ P.digraphAbs G = Q.digraphAbs H

section SetRelation

variable {α S T U : Type*} {D : SetData α S} {E : SetData α T}
  {F : SetData α U} {s s₁ s₂ : S} {t t₁ t₂ : T} {u : U} {x : α}

/-- A well-formed represented set is related to itself. -/
theorem SetRel.refl (h : D.invar s) : SetRel D D s s := ⟨h, h, rfl⟩

/-- The set relation is symmetric. -/
theorem SetRel.symm (h : SetRel D E s t) : SetRel E D t s :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- The set relation is transitive. -/
theorem SetRel.trans (h₁ : SetRel D E s t) (h₂ : SetRel E F t u) :
    SetRel D F s u :=
  ⟨h₁.1, h₂.2.1, h₁.2.2.trans h₂.2.2⟩

/-- Empty sets are related, in any two implementations. -/
theorem setRel_empty : SetRel D E D.empty E.empty :=
  ⟨D.invar_empty, E.invar_empty, by rw [D.set_empty, E.set_empty]⟩

/-- Inserting the same element into related sets keeps them related. -/
theorem SetRel.insert (h : SetRel D E s t) :
    SetRel D E (D.insert x s) (E.insert x t) :=
  ⟨D.invar_insert h.1, E.invar_insert h.2.1, by
    rw [D.set_insert h.1, E.set_insert h.2.1, h.2.2]⟩

/-- Deleting the same element from related sets keeps them related. -/
theorem SetRel.delete (h : SetRel D E s t) :
    SetRel D E (D.delete x s) (E.delete x t) :=
  ⟨D.invar_delete h.1, E.invar_delete h.2.1, by
    rw [D.set_delete h.1, E.set_delete h.2.1, h.2.2]⟩

/-- Membership tests agree on related sets, as booleans and not just as
propositions. -/
theorem SetRel.isin_eq (h : SetRel D E s t) : D.isin s x = E.isin t x := by
  apply Bool.eq_iff_iff.mpr
  rw [D.set_isin h.1, E.set_isin h.2.1, h.2.2]

/-- Related sets represent the same elements. -/
theorem SetRel.mem_tSet_iff (h : SetRel D E s t) :
    x ∈ D.tSet s ↔ x ∈ E.tSet t := by rw [h.2.2]

/-- The binary `Set2` operations preserve the relation.  Together with
`insert`, `delete`, and `isin_eq`, these are the parametricity rules a
stepwise refinement would chain together. -/
theorem SetRel.union {ops : Set2Ops α S D} {ops' : Set2Ops α T E}
    (h₁ : SetRel D E s₁ t₁) (h₂ : SetRel D E s₂ t₂) :
    SetRel D E (ops.union s₁ s₂) (ops'.union t₁ t₂) :=
  ⟨ops.invar_union h₁.1 h₂.1, ops'.invar_union h₁.2.1 h₂.2.1, by
    rw [ops.set_union h₁.1 h₂.1, ops'.set_union h₁.2.1 h₂.2.1, h₁.2.2, h₂.2.2]⟩

/-- Intersection preserves the set relation. -/
theorem SetRel.inter {ops : Set2Ops α S D} {ops' : Set2Ops α T E}
    (h₁ : SetRel D E s₁ t₁) (h₂ : SetRel D E s₂ t₂) :
    SetRel D E (ops.inter s₁ s₂) (ops'.inter t₁ t₂) :=
  ⟨ops.invar_inter h₁.1 h₂.1, ops'.invar_inter h₁.2.1 h₂.2.1, by
    rw [ops.set_inter h₁.1 h₂.1, ops'.set_inter h₁.2.1 h₂.2.1, h₁.2.2, h₂.2.2]⟩

/-- Difference preserves the set relation. -/
theorem SetRel.diff {ops : Set2Ops α S D} {ops' : Set2Ops α T E}
    (h₁ : SetRel D E s₁ t₁) (h₂ : SetRel D E s₂ t₂) :
    SetRel D E (ops.diff s₁ s₂) (ops'.diff t₁ t₂) :=
  ⟨ops.invar_diff h₁.1 h₂.1, ops'.invar_diff h₁.2.1 h₂.2.1, by
    rw [ops.set_diff h₁.1 h₂.1, ops'.set_diff h₁.2.1 h₂.2.1, h₁.2.2, h₂.2.2]⟩

end SetRelation

private theorem optionRel_mono {A B : Type*} {R : A → B → Prop}
    {o : Option A} {q : Option B} : Option.Rel R o q →
    (o = none ↔ q = none) := by
  intro h; cases h <;> simp

private theorem optionRel_symm {A B : Type*} {R : A → B → Prop}
    {Rinv : B → A → Prop} {o : Option A} {q : Option B}
    (hR : ∀ a b, R a b → Rinv b a) (h : Option.Rel R o q) :
    Option.Rel Rinv q o := by
  cases h with
  | none => exact .none
  | some hab => exact .some (hR _ _ hab)

private theorem optionRel_trans {A B C : Type*} {R : A → B → Prop}
    {R' : B → C → Prop} {R₂ : A → C → Prop} {o : Option A} {q : Option B}
    {r : Option C} (hR : ∀ a b c, R a b → R' b c → R₂ a c)
    (h₁ : Option.Rel R o q) (h₂ : Option.Rel R' q r) : Option.Rel R₂ o r := by
  cases h₁ with
  | none => cases h₂; exact .none
  | some hab => cases h₂ with | some hbc => exact .some (hR _ _ _ hab hbc)

private theorem optionRel_getD {A B : Type*} {R : A → B → Prop}
    {o : Option A} {q : Option B} {a : A} {b : B}
    (h : Option.Rel R o q) (hab : R a b) : R (o.getD a) (q.getD b) := by
  cases h with
  | none => exact hab
  | some hab => exact hab

private theorem optionRel_some {A B : Type*} {R : A → B → Prop}
    {a : A} {q : Option B} (h : Option.Rel R (some a) q) :
    ∃ b, q = some b ∧ R a b := by
  cases h with
  | some hab => exact ⟨_, rfl, hab⟩

section MapRelation

variable {K A B C M N L : Type*} {R : A → B → Prop} {R' : B → C → Prop}
  {D : MapData K A M} {E : MapData K B N} {F : MapData K C L}
  {m : M} {n : N} {l : L} {k : K}

/-- The map relation is symmetric when the value relation is reversed with it. -/
theorem MapRel.symm {Rinv : B → A → Prop}
    (hR : ∀ a b, R a b → Rinv b a) (h : MapRel R D E m n) :
    MapRel Rinv E D n m := by
  exact ⟨h.2.1, h.1, fun k => optionRel_symm hR (h.2.2 k)⟩

/-- The map relation is transitive when the value relations compose. -/
theorem MapRel.trans {R₂ : A → C → Prop}
    (hR : ∀ a b c, R a b → R' b c → R₂ a c)
    (h₁ : MapRel R D E m n) (h₂ : MapRel R' E F n l) :
    MapRel R₂ D F m l := by
  exact ⟨h₁.1, h₂.2.1,
    fun k => optionRel_trans hR (h₁.2.2 k) (h₂.2.2 k)⟩

/-- Empty maps are related, for any value relation. -/
theorem mapRel_empty : MapRel R D E D.empty E.empty := by
  refine ⟨D.invar_empty, E.invar_empty, fun k => ?_⟩
  rw [D.lookup_empty, E.lookup_empty]
  exact .none

/-- Lookups in related maps are related, by unpacking the relation at
one key. -/
theorem MapRel.lookup_rel (h : MapRel R D E m n) :
    Option.Rel R (D.lookup m k) (E.lookup n k) := h.2.2 k

/-- Related maps store the same keys.  This is what the observational
graph relation deliberately doesn't give. -/
theorem MapRel.lookup_eq_none_iff (h : MapRel R D E m n) :
    D.lookup m k = none ↔ E.lookup n k = none :=
  optionRel_mono (h.2.2 k)

/-- Updating related maps at one key with related values keeps them related. -/
theorem MapRel.update {a : A} {b : B} (hab : R a b)
    (h : MapRel R D E m n) :
    MapRel R D E (D.update k a m) (E.update k b n) := by
  refine ⟨D.invar_update h.1, E.invar_update h.2.1, fun k' => ?_⟩
  by_cases hkk : k' = k
  · subst hkk
    rw [(D.lookup_update h.1).1, (E.lookup_update h.2.1).1]
    exact .some hab
  · rw [(D.lookup_update h.1).2 hkk, (E.lookup_update h.2.1).2 hkk]
    exact h.2.2 k'

/-- Deleting one key from related maps keeps them related. -/
theorem MapRel.delete (h : MapRel R D E m n) :
    MapRel R D E (D.delete k m) (E.delete k n) := by
  refine ⟨D.invar_delete h.1, E.invar_delete h.2.1, fun k' => ?_⟩
  by_cases hkk : k' = k
  · subst hkk
    rw [(D.lookup_delete h.1).1, (E.lookup_delete h.2.1).1]
    exact .none
  · rw [(D.lookup_delete h.1).2 hkk, (E.lookup_delete h.2.1).2 hkk]
    exact h.2.2 k'

/-- With equality as the value relation, related maps have literally
the same lookup function. -/
theorem MapRel.lookup_eq {m n : M} (h : MapRel (· = ·) D D m n) :
    D.lookup m k = D.lookup n k := by
  cases hm : D.lookup m k with
  | none => rw [(MapRel.lookup_eq_none_iff h).mp hm]
  | some a =>
      have hrel := h.2.2 k
      rw [hm] at hrel
      obtain ⟨b, hb, hab⟩ := optionRel_some hrel
      rw [hb, hab]

end MapRelation

section GraphRelation

variable {V A S A' S' A'' S'' : Type*} {P : PairGraphData V A S}
  {Q : PairGraphData V A' S'} {R : PairGraphData V A'' S''}
  {G : A} {H : A'} {I : A''} {u v : V}

/-- A well-formed represented graph is observationally related to itself. -/
theorem GraphRel.refl (h : P.graphInv G) : GraphRel P P G G := ⟨h, h, rfl⟩

/-- The observational graph relation is symmetric. -/
theorem GraphRel.symm (h : GraphRel P Q G H) : GraphRel Q P H G :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- The observational graph relation is transitive. -/
theorem GraphRel.trans (h₁ : GraphRel P Q G H) (h₂ : GraphRel Q R H I) :
    GraphRel P R G I :=
  ⟨h₁.1, h₂.2.1, h₁.2.2.trans h₂.2.2⟩

/-- The strong adjacency-map relation is symmetric. -/
theorem AdjMapRel.symm (h : AdjMapRel P Q G H) : AdjMapRel Q P H G :=
  MapRel.symm (fun _ _ hab => hab.symm) h

/-- A stored neighbourhood in an `AdjMapRel` has a related stored
counterpart, and both are well formed. -/
private theorem AdjMapRel.graphInv_left (h : AdjMapRel P Q G H) :
    P.graphInv G := by
  refine ⟨h.1, fun v s hs => ?_⟩
  have hrel := h.2.2 v
  rw [hs] at hrel
  obtain ⟨_, _, hab⟩ := optionRel_some hrel
  exact hab.1

private theorem AdjMapRel.graphInv_right (h : AdjMapRel P Q G H) :
    Q.graphInv H := h.symm.graphInv_left

/-- Related adjacency maps have related neighbourhoods, including at
keys neither map stores, where both neighbourhoods are empty. -/
theorem AdjMapRel.neighb_rel (h : AdjMapRel P Q G H) :
    SetRel P.vset.toSetData Q.vset.toSetData (P.neighb G u) (Q.neighb H u) := by
  unfold PairGraphData.neighb
  exact optionRel_getD (h.2.2 u) setRel_empty

/-- The strong relation implies the observational one. -/
theorem AdjMapRel.graphRel (h : AdjMapRel P Q G H) : GraphRel P Q G H := by
  refine ⟨h.graphInv_left, h.graphInv_right, ?_⟩
  ext ⟨a, b⟩
  rw [← P.are_connected_abs h.graphInv_left,
    ← Q.are_connected_abs h.graphInv_right, h.neighb_rel.2.2]

/-- Even observationally related graphs have related neighbourhoods,
because a neighbourhood's abstraction is read off the abstract graph.
This small fact carries the DFS simulation below: the search only ever
inspects a graph through `neighb`, and `GraphRel` already pins that
down. -/
theorem GraphRel.neighb_rel (h : GraphRel P Q G H) :
    SetRel P.vset.toSetData Q.vset.toSetData (P.neighb G u) (Q.neighb H u) :=
  ⟨P.neighb_invar h.1, Q.neighb_invar h.2.1, by
    rw [P.neighbourhood_abs h.1, Q.neighbourhood_abs h.2.1, h.2.2]⟩

/-- Empty adjacency maps represent the same empty graph. -/
theorem graphRel_empty : GraphRel P Q P.adjmap.empty Q.adjmap.empty :=
  ⟨P.graphInv_empty, Q.graphInv_empty, by
    rw [P.digraphAbs_empty, Q.digraphAbs_empty]⟩

/-- Edge insertion and deletion preserve the observational relation.
Each side's abstract graph changes in the same way, by the abstraction
theorems for edge insertion and deletion. -/
theorem GraphRel.addEdge (h : GraphRel P Q G H) :
    GraphRel P Q (P.addEdge G u v) (Q.addEdge H u v) :=
  ⟨P.graphInv_addEdge h.1, Q.graphInv_addEdge h.2.1, by
    rw [P.digraph_abs_insert h.1, Q.digraph_abs_insert h.2.1, h.2.2]⟩

/-- Deleting the same edge from observationally related graphs keeps them related. -/
theorem GraphRel.deleteEdge (h : GraphRel P Q G H) :
    GraphRel P Q (P.deleteEdge G u v) (Q.deleteEdge H u v) :=
  ⟨P.graphInv_deleteEdge h.1, Q.graphInv_deleteEdge h.2.1, by
    rw [P.digraph_abs_delete h.1, Q.digraph_abs_delete h.2.1, h.2.2]⟩

/-- The strong relation transfers finiteness of the stored keys, since
the stored keys are the same.  There's no `GraphRel` version: one side
may store empty neighbourhoods at infinitely many vertices while the
other stores nothing, and both still represent the empty graph. -/
theorem AdjMapRel.finiteGraph_iff (h : AdjMapRel P Q G H) :
    P.finiteGraph G ↔ Q.finiteGraph H := by
  have hkeys : {v | P.adjmap.lookup G v ≠ none} =
      {v | Q.adjmap.lookup H v ≠ none} := by
    ext v
    simp only [Set.mem_ofPred_eq, ne_eq, MapRel.lookup_eq_none_iff h]
  unfold PairGraphData.finiteGraph
  rw [hkeys]

/-- Abstract-graph facts transfer across `GraphRel` by rewriting, which
sounds trivial and is still the point: vertices, neighbourhoods, walks,
reachability, and distances never mention a representation. -/
theorem GraphRel.dVs_eq (h : GraphRel P Q G H) :
    dVs (P.digraphAbs G) = dVs (Q.digraphAbs H) := by rw [h.2.2]

/-- Reachability is the same in observationally related graphs. -/
theorem GraphRel.reachable_iff (h : GraphRel P Q G H) :
    reachable (P.digraphAbs G) u v ↔ reachable (Q.digraphAbs H) u v := by
  rw [h.2.2]

/-- Pairwise `distance` values are the same in observationally related graphs. -/
theorem GraphRel.distance_eq (h : GraphRel P Q G H) :
    distance (P.digraphAbs G) u v = distance (Q.digraphAbs H) u v := by
  rw [h.2.2]

/-- A represented graph represents a named abstract graph when it is well
formed and its abstraction is that graph. `GraphRel`, by contrast, compares
two represented sides directly. -/
def RepresentsGraph (P : PairGraphData V A S) (G : A) (E : DGraph V) : Prop :=
  P.graphInv G ∧ P.digraphAbs G = E

/-- Two implementations of one abstract graph are observationally
related, so every BFS and DFS transfer below can start from the
abstract graph rather than from a preferred representation. -/
theorem GraphRel.of_represents {E : DGraph V}
    (h₁ : RepresentsGraph P G E) (h₂ : RepresentsGraph Q H E) :
    GraphRel P Q G H :=
  ⟨h₁.1, h₂.1, h₁.2.trans h₂.2.symm⟩

/-- A graph that represents an abstract graph is related to itself. -/
theorem RepresentsGraph.graphRel_self {E : DGraph V} (h : RepresentsGraph P G E) :
    GraphRel P P G G :=
  GraphRel.refl h.1

/-- Edge insertion refines insertion in the abstract graph. -/
theorem RepresentsGraph.addEdge {E : DGraph V} (h : RepresentsGraph P G E) :
    RepresentsGraph P (P.addEdge G u v) (insert (u, v) E) :=
  ⟨P.graphInv_addEdge h.1, by rw [P.digraph_abs_insert h.1, h.2]⟩

/-- Edge deletion represents removing that edge from the abstract graph. -/
theorem RepresentsGraph.deleteEdge {E : DGraph V} (h : RepresentsGraph P G E) :
    RepresentsGraph P (P.deleteEdge G u v) (E \ {(u, v)}) :=
  ⟨P.graphInv_deleteEdge h.1, by rw [P.digraph_abs_delete h.1, h.2]⟩

end GraphRelation

end DataRefinement

/-! ### BFS doesn't see the representation

One BFS step is specified entirely by abstractions: the new frontier is
the undiscovered neighbours of the old frontier, the DAG gains exactly
the frontier's edges to undiscovered vertices, and the visited set is
what had been discovered.  Those are the conditional specification
fields every `BFSData` carries, so related states stay related through
a step, provided the graphs agree.  The only point where a representation
could leak in is the loop test, which compares a represented frontier
with the represented empty set.  Choice in `SetChooseData` closes that
hole: a well-formed set is the empty representation exactly when it
represents nothing, so both sides take the same branch. -/

section BFSRefinement

variable {V A S A' S' : Type*} [DecidableEq S] [DecidableEq S']
  {C : BFSContext V A S} {D : BFSContext V A' S'}

/-- Related BFS states: both well formed, with the same abstract
frontier, visited set, and parents DAG.  The graph itself lives in the
contexts, so the theorems below take its equality separately, in the
form `GraphRel` would give. -/
def BFSStateRel (C : BFSContext V A S) (D : BFSContext V A' S')
    (β : BFSState A S) (γ : BFSState A' S') : Prop :=
  C.invar_well_formed β ∧ D.invar_well_formed γ ∧
    C.tSet β.current = D.tSet γ.current ∧
    C.tSet β.visited = D.tSet γ.visited ∧ C.dag β = D.dag γ

variable {β : BFSState A S} {γ : BFSState A' S'}

/-- The breadth-first state relation is symmetric. -/
theorem BFSStateRel.symm (h : BFSStateRel C D β γ) : BFSStateRel D C γ β :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩

private theorem BFSStateRel.discovered_eq (h : BFSStateRel C D β γ) :
    C.discovered β = D.discovered γ := by
  unfold BFSData.discovered
  rw [h.2.2.2.1, h.2.2.1]

/-- The represented emptiness test gives the same answer on both sides.
This is the lemma the fuel induction turns on. -/
theorem BFSStateRel.current_eq_empty_iff (h : BFSStateRel C D β γ) :
    β.current = C.P.vset.empty ↔ γ.current = D.P.vset.empty := by
  rw [C.P.vset.eq_empty_iff_tSet_eq_empty h.1.2.1,
    D.P.vset.eq_empty_iff_tSet_eq_empty h.2.1.2.1]
  change C.tSet β.current = ∅ ↔ D.tSet γ.current = ∅
  rw [h.2.2.1]

/-- **One step preserves the relation**, when the two contexts have the
same abstract graph.  No hypothesis about subsets, distances, or
reachability is needed; the operation specifications are enough. -/
theorem BFSStateRel.step (hG : C.graph = D.graph)
    (h : BFSStateRel C D β γ) : BFSStateRel C D (C.step β) (D.step γ) := by
  refine ⟨C.invar_well_formed_step h.1, D.invar_well_formed_step h.2.1,
    ?_, ?_, ?_⟩
  · rw [C.step_current h.1, D.step_current h.2.1, h.2.2.1, hG,
      h.discovered_eq]
  · rw [C.step_visited h.1, D.step_visited h.2.1, h.discovered_eq]
  · rw [C.step_dag h.1, D.step_dag h.2.1, h.2.2.2.2, h.2.2.1, hG,
      h.discovered_eq]

/-- Any number of breadth-first steps preserves the state relation, when the
contexts have the same abstract graph. -/
theorem BFSStateRel.iterate (hG : C.graph = D.graph)
    (h : BFSStateRel C D β γ) (k : ℕ) :
    BFSStateRel C D ((C.step)^[k] β) ((D.step)^[k] γ) := by
  induction k with
  | zero => exact h
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ih.step hG

/-- Any amount of fuel preserves the relation, including fuel that runs
out in the middle and fuel left over after the frontier empties. -/
theorem BFSStateRel.bfsFuel (hG : C.graph = D.graph)
    (h : BFSStateRel C D β γ) (n : ℕ) :
    BFSStateRel C D (C.bfsFuel n β) (D.bfsFuel n γ) := by
  induction n generalizing β γ with
  | zero => exact h
  | succ n ih =>
      by_cases hc : β.current ≠ C.P.vset.empty
      · have hd : γ.current ≠ D.P.vset.empty :=
          fun hd => hc (h.current_eq_empty_iff.mpr hd)
        have e₁ : C.bfsFuel (n + 1) β = C.bfsFuel n (C.step β) := by
          simp [BFSData.bfsFuel, hc]
        have e₂ : D.bfsFuel (n + 1) γ = D.bfsFuel n (D.step γ) := by
          simp [BFSData.bfsFuel, hd]
        rw [e₁, e₂]
        exact ih (h.step hG)
      · have hc' : β.current = C.P.vset.empty := of_not_not hc
        have hd' : γ.current = D.P.vset.empty := h.current_eq_empty_iff.mp hc'
        have e₁ : C.bfsFuel (n + 1) β = β := by simp [BFSData.bfsFuel, hc']
        have e₂ : D.bfsFuel (n + 1) γ = γ := by simp [BFSData.bfsFuel, hd']
        rw [e₁, e₂]
        exact h

/-- The measure that sizes `bfs`'s fuel is itself representation
independent, so the top-level runs don't merely end in the same place —
they're given the same fuel. -/
theorem BFSStateRel.bfsMeasure_eq (hG : C.graph = D.graph)
    (h : BFSStateRel C D β γ) : C.bfsMeasure β = D.bfsMeasure γ := by
  unfold BFSData.bfsMeasure
  rw [hG, h.discovered_eq]
  by_cases hc : β.current = C.P.vset.empty
  · rw [ite_eq_left hc, ite_eq_left (h.current_eq_empty_iff.mp hc)]
  · rw [ite_eq_right hc,
      ite_eq_right (fun hd => hc (h.current_eq_empty_iff.mpr hd))]

/-- The whole measure-fueled breadth-first run preserves the state relation,
when the contexts have the same abstract graph. -/
theorem BFSStateRel.bfs (hG : C.graph = D.graph) (h : BFSStateRel C D β γ) :
    BFSStateRel C D (C.bfs β) (D.bfs γ) := by
  unfold BFSData.bfs
  rw [h.bfsMeasure_eq hG]
  exact h.bfsFuel hG _

/-- Initial states are related when the sources represent the same set.
The graphs don't even need to agree for this step; they enter at the
first frontier expansion. -/
theorem bfsStateRel_initialState (hsrc : C.sources = D.sources) :
    BFSStateRel C D C.initialState D.initialState := by
  refine ⟨C.initialState_props.1, D.initialState_props.1, hsrc, ?_, ?_⟩
  · change C.P.vset.tSet C.P.vset.empty = D.P.vset.tSet D.P.vset.empty
    rw [C.P.vset.set_empty, D.P.vset.set_empty]
  · change C.P.digraphAbs C.P.adjmap.empty = D.P.digraphAbs D.P.adjmap.empty
    rw [C.P.digraphAbs_empty, D.P.digraphAbs_empty]

/-- **BFS transfer, whole runs.**  Two contexts with the same abstract
graph and the same sources finish with the same frontier, visited set,
and parents DAG, whatever either representation is. -/
theorem bfs_rel_of_graph_eq (hG : C.graph = D.graph)
    (hsrc : C.sources = D.sources) :
    BFSStateRel C D (C.bfs C.initialState) (D.bfs D.initialState) :=
  (bfsStateRel_initialState hsrc).bfs hG

/-- The visited set of a finished breadth-first run is exactly the set of
vertices reachable from a source. This combines the unvisited correctness
statement with the reachable-frontier invariant, and it is what lets the
transitive-closure module identify its output with a breadth-first run.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`BFS_correct_1`)][abdulaziz2025graphtraversalafp]; the exact visited-set characterization is
assembled here. -/
theorem BFSContext.mem_bfs_visited_iff {t : V} :
    t ∈ C.tSet (C.bfs C.initialState).visited ↔
      ∃ u ∈ C.sources, reachable C.graph u t := by
  constructor
  · intro ht
    have hR := C.invar_current_reachable_bfs C.initialState_props.1
      C.initialState_props.2.2.2.2.2.1
    have hdis : t ∈ C.discovered (C.bfs C.initialState) := Or.inl ht
    have hfin : C.dist t ≠ ⊤ := ne_of_lt (hR t hdis)
    exact distanceSet_ne_top_iff.mp hfin
  · rintro ⟨u, hu, hreach⟩
    by_contra ht
    obtain ⟨p, hp⟩ := reachable_exists_vwalkBet hreach
    exact C.bfs_correct_unvisited hu ht ⟨p, hp⟩

end BFSRefinement

/-! ### DFS sees the representation in exactly one place

DFS inspects its graph through neighbourhoods and its seen set through
difference and insertion, and all of that is pinned down by abstractions.
The exception is `sel`.  When a vertex has several unseen neighbours,
which one goes on the stack is a genuine choice, and two implementations
that choose differently really do run different searches — different
stacks, different seen sets at intermediate points, possibly different
walks at the end.  A simulation theorem that ignored this would simply
be false.

So the simulation takes choice compatibility as a hypothesis. The concrete
section discharges it when both sides use `Std` tree sets, whose choice is
the least element; for classical `Finset` choice there is a weaker statement,
that the answer doesn't depend on the representation at all. -/

section DFSRefinement

/-- Two choice operations are compatible when they pick the same element
from related nonempty sets.  Nonemptiness is stated on the left only,
since related well-formed sets are empty together. -/
def ChoiceRel {α S T : Type*} (D : SetChooseData α S)
    (E : SetChooseData α T) : Prop :=
  ∀ {s t}, SetRel D.toSetData E.toSetData s t → s ≠ D.empty →
    D.sel s = E.sel t

variable {V A S A' S' : Type*} [DecidableEq V] [DecidableEq S]
  [DecidableEq S'] {C : DFSContext V A S} {D : DFSContext V A' S'}

/-- Related DFS states: the same stack, the same return value, and
related seen sets.  Stacks are lists of vertices on both sides, so
equality is the right relation there. -/
def DFSStateRel (C : DFSContext V A S) (D : DFSContext V A' S')
    (σ : DFSState V S) (τ : DFSState V S') : Prop :=
  σ.stack = τ.stack ∧ σ.ret = τ.ret ∧
    SetRel C.P.vset.toSetData D.P.vset.toSetData σ.seen τ.seen

variable {σ : DFSState V S} {τ : DFSState V S'}

/-- The depth-first state relation is symmetric. -/
theorem DFSStateRel.symm (h : DFSStateRel C D σ τ) : DFSStateRel D C τ σ :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- The depth-first answer is reachability, in any context: the run reports
`reachable` exactly when the target is reachable from the source in the
abstract graph.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`, `DFS_correct_1`
and `DFS_correct_2`)][abdulaziz2025graphtraversalafp]; the reachability equivalence is assembled
here. -/
theorem DFSContext.dfs_ret_reachable_iff :
    (C.dfs C.initialState).ret = .reachable ↔
      reachable (C.P.digraphAbs C.G) C.s C.t := by
  rw [C.dfs_reachable_iff_exists_distinct_walk]
  constructor
  · rintro ⟨p, -, hp⟩
    exact hp.reachable
  · intro h
    obtain ⟨p, hp⟩ := reachable_exists_distinct_vwalkBet h
    exact ⟨p, hp.2, hp.1⟩

/-- **Observational DFS transfer.**  Contexts with the same graph,
source, and target return the same answer, with no condition on choice.
Their stacks may still differ. -/
theorem dfs_ret_eq_of_graph_eq
    (hG : C.P.digraphAbs C.G = D.P.digraphAbs D.G)
    (hs : C.s = D.s) (ht : C.t = D.t) :
    (C.dfs C.initialState).ret = (D.dfs D.initialState).ret := by
  have key : (C.dfs C.initialState).ret = .reachable ↔
      (D.dfs D.initialState).ret = .reachable := by
    rw [C.dfs_ret_reachable_iff, D.dfs_ret_reachable_iff, hG, hs, ht]
  cases hC : (C.dfs C.initialState).ret <;>
    cases hD : (D.dfs D.initialState).ret <;> simp_all

/-- **The DFS simulation.** With the same target and compatible choice,
related states stay
related through any amount of fuel: the same pushes, the same pops, the
same return.  The graph hypothesis is observational, since
`GraphRel.neighb_rel` already relates the neighbourhoods the algorithm
differences against the seen set. -/
theorem DFSStateRel.dfsFuel (hG : GraphRel C.P D.P C.G D.G)
    (ht : C.t = D.t) (hsel : ChoiceRel C.P.vset D.P.vset)
    (h : DFSStateRel C D σ τ) (n : ℕ) :
    DFSStateRel C D (C.dfsFuel n σ) (D.dfsFuel n τ) := by
  induction n generalizing σ τ with
  | zero => exact h
  | succ n ih =>
      obtain ⟨hstack, hret, hseen⟩ := h
      cases hsσ : σ.stack with
      | nil =>
          have hsτ : τ.stack = [] := by rw [← hstack, hsσ]
          have e₁ : C.dfsFuel (n + 1) σ = C.dfsRet1 σ := by
            simp [DFSData.dfsFuel, hsσ]
          have e₂ : D.dfsFuel (n + 1) τ = D.dfsRet1 τ := by
            simp [DFSData.dfsFuel, hsτ]
          rw [e₁, e₂]
          exact ⟨hstack, rfl, hseen⟩
      | cons v tl =>
          have hsτ : τ.stack = v :: tl := by rw [← hstack, hsσ]
          by_cases hv : v = C.t
          · have hv' : v = D.t := ht ▸ hv
            have e₁ : C.dfsFuel (n + 1) σ = C.dfsRet2 σ := by
              simp [DFSData.dfsFuel, hsσ, hv]
            have e₂ : D.dfsFuel (n + 1) τ = D.dfsRet2 τ := by
              simp [DFSData.dfsFuel, hsτ, hv']
            rw [e₁, e₂]
            exact ⟨hstack, rfl, hseen⟩
          · have hv' : v ≠ D.t := fun hh => hv (ht ▸ hh)
            have hdiff : SetRel C.P.vset.toSetData D.P.vset.toSetData
                (C.set2.diff (C.P.neighb C.G v) σ.seen)
                (D.set2.diff (D.P.neighb D.G v) τ.seen) :=
              hG.neighb_rel.diff hseen
            by_cases hd : C.set2.diff (C.P.neighb C.G v) σ.seen ≠
                C.P.vset.empty
            · have hd' : D.set2.diff (D.P.neighb D.G v) τ.seen ≠
                  D.P.vset.empty := by
                intro hh
                apply hd
                apply (C.P.vset.eq_empty_iff_tSet_eq_empty hdiff.1).mpr
                rw [hdiff.2.2, hh]
                exact D.P.vset.set_empty
              have e₁ : C.dfsFuel (n + 1) σ = C.dfsFuel n (C.dfsUpd1 σ) := by
                simp [DFSData.dfsFuel, hsσ, hv, hd]
              have e₂ : D.dfsFuel (n + 1) τ = D.dfsFuel n (D.dfsUpd1 τ) := by
                simp [DFSData.dfsFuel, hsτ, hv', hd']
              rw [e₁, e₂, C.dfsUpd1_of_stack hsσ, D.dfsUpd1_of_stack hsτ,
                hsel hdiff hd]
              exact ih ⟨by rw [hstack], hret, hseen.insert⟩
            · have hd₀ : C.set2.diff (C.P.neighb C.G v) σ.seen =
                  C.P.vset.empty := of_not_not hd
              have hd' : D.set2.diff (D.P.neighb D.G v) τ.seen =
                  D.P.vset.empty := by
                apply (D.P.vset.eq_empty_iff_tSet_eq_empty hdiff.2.1).mpr
                rw [← hdiff.2.2, hd₀]
                exact C.P.vset.set_empty
              have e₁ : C.dfsFuel (n + 1) σ = C.dfsFuel n (C.dfsUpd2 σ) := by
                simp [DFSData.dfsFuel, hsσ, hv, hd₀]
              have e₂ : D.dfsFuel (n + 1) τ = D.dfsFuel n (D.dfsUpd2 τ) := by
                simp [DFSData.dfsFuel, hsτ, hv', hd']
              rw [e₁, e₂]
              exact ih ⟨by simp [DFSData.dfsUpd2, hstack], hret, hseen⟩

/-- Related depth-first states have the same length potential, so the two
top-level runs are given the same fuel. -/
theorem DFSStateRel.dfsMeasure_eq (hG : GraphRel C.P D.P C.G D.G)
    (h : DFSStateRel C D σ τ) : C.dfsMeasure σ = D.dfsMeasure τ := by
  unfold DFSData.dfsMeasure DFSData.call_1_measure
  rw [hG.2.2, h.2.2.2.2, h.1]

/-- The whole depth-first run preserves the state relation, under an
observational graph relation, the same target, and compatible choice. -/
theorem DFSStateRel.dfs (hG : GraphRel C.P D.P C.G D.G)
    (ht : C.t = D.t) (hsel : ChoiceRel C.P.vset D.P.vset)
    (h : DFSStateRel C D σ τ) :
    DFSStateRel C D (C.dfs σ) (D.dfs τ) := by
  rw [C.dfs_eq_dfsFuel_dfsMeasure_add_one h.2.2.1,
    D.dfs_eq_dfsFuel_dfsMeasure_add_one h.2.2.2.1, h.dfsMeasure_eq hG]
  exact h.dfsFuel hG ht hsel _

/-- Initial depth-first states are related when the sources agree. -/
theorem dfsStateRel_initialState (hs : C.s = D.s) :
    DFSStateRel C D C.initialState D.initialState := by
  refine ⟨by simp [DFSData.initialState, hs], rfl, ?_⟩
  change SetRel _ _ (C.P.vset.insert C.s C.P.vset.empty)
    (D.P.vset.insert D.s D.P.vset.empty)
  rw [hs]
  exact setRel_empty.insert

/-- **DFS transfer, whole runs**, under compatible choice: same final
stack, same seen set as a mathematical set, same answer. -/
theorem dfs_rel_of_graphRel (hG : GraphRel C.P D.P C.G D.G)
    (hs : C.s = D.s) (ht : C.t = D.t)
    (hsel : ChoiceRel C.P.vset D.P.vset) :
    DFSStateRel C D (C.dfs C.initialState) (D.dfs D.initialState) :=
  (dfsStateRel_initialState hs).dfs hG ht hsel

end DFSRefinement

/-! ### From an edge list to `Finset` and `Std` contexts

An edge list is a common starting point for the two concrete representations
in this development, and it is also what the transitive-closure module
consumes. This section builds both graphs from one list, proves that each
represents exactly those edges, and packages the search contexts. -/

section ConcreteRefinement

variable {V : Type*} [Ord V] [Std.TransOrd V] [Std.LawfulEqOrd V]
  [DecidableEq V] [Inhabited V]

/-- A `Std` tree set from a list, by folding insertion. -/
def treeSetOfList (l : List V) : TreeVertexSet V :=
  l.foldl (fun s x => s.insert x) ∅

omit [DecidableEq V] [Inhabited V] in
/-- Membership in a tree set built from a list is membership in the list. -/
theorem tree_mem_ofList {l : List V} {x : V} :
    x ∈ treeSetOfList l ↔ x ∈ l := by
  have key : ∀ (l : List V) (s : TreeVertexSet V),
      x ∈ l.foldl (fun s y => s.insert y) s ↔ x ∈ s ∨ x ∈ l := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons a l ih =>
        intro s
        simp only [List.foldl_cons, ih, List.mem_cons,
          Std.ExtTreeSet.mem_insert, Std.compare_eq_iff_eq]
        tauto
  unfold treeSetOfList
  rw [key]
  simp

/-- The adjacency function of an edge list.  A vertex that starts no
edge in the list stores nothing, which is what makes the stored keys
finite by construction rather than by hypothesis. -/
def finsetGraphOfEdges (l : List (V × V)) : V → Option (Finset V) :=
  fun u =>
    if u ∈ l.map Prod.fst then
      some ((l.filter fun e => e.1 = u).map Prod.snd).toFinset
    else none

omit [DecidableEq V] in
/-- The `Std` graph built from an edge list represents exactly the listed
edges. -/
theorem treeGraphOfEdges_digraphAbs (l : List (V × V)) :
    (treePairGraph V).digraphAbs (treeGraphOfEdges l) = {e | e ∈ l} := by
  ext ⟨u, v⟩
  exact treeGraphOfEdges_mem_digraphAbs

omit [Ord V] [Std.TransOrd V] [Std.LawfulEqOrd V] in
/-- The adjacency function of an edge list represents exactly the listed edges. -/
theorem finsetGraphOfEdges_digraphAbs (l : List (V × V)) :
    (finsetPairGraph V).digraphAbs (finsetGraphOfEdges l) = {e | e ∈ l} := by
  ext ⟨u, v⟩
  rw [finsetPairGraph_mem_digraphAbs_getD]
  unfold finsetGraphOfEdges
  by_cases hu : u ∈ l.map Prod.fst
  · rw [ite_eq_left hu]
    simp only [Option.getD_some, List.mem_toFinset, List.mem_map,
      List.mem_filter, Set.mem_ofPred_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨hmem, rfl⟩, rfl⟩
      exact hmem
    · intro h
      exact ⟨(u, v), ⟨h, rfl⟩, rfl⟩
  · rw [ite_eq_right hu]
    simp only [Option.getD_none, Finset.notMem_empty, Set.mem_ofPred_eq, false_iff]
    intro h
    exact hu (List.mem_map_of_mem h)

omit [Ord V] [Std.TransOrd V] [Std.LawfulEqOrd V] [Inhabited V] in
/-- The adjacency function of an edge list stores finitely many keys, because
it stores only sources of listed edges. -/
theorem finsetGraphOfEdges_finite_keys (l : List (V × V)) :
    {u | finsetGraphOfEdges l u ≠ none}.Finite := by
  apply Set.Finite.subset (l.map Prod.fst).finite_toSet
  intro u hu
  by_contra hmem
  apply hu
  unfold finsetGraphOfEdges
  have hmem' : u ∉ l.map Prod.fst := hmem
  rw [ite_eq_right hmem']

/-- The `Std` and `Finset` graphs built from one edge list are observationally
related. The strong relation need not hold in general, because the builders
are not required to store the same empty neighbourhoods. -/
theorem graphRel_tree_finset_ofEdges (l : List (V × V)) :
    GraphRel (treePairGraph V) (finsetPairGraph V)
      (treeGraphOfEdges l) (finsetGraphOfEdges l) :=
  ⟨treePairGraph_graphInv, finsetPairGraph_graphInv, by
    rw [treeGraphOfEdges_digraphAbs, finsetGraphOfEdges_digraphAbs]⟩

omit [DecidableEq V] in
/-- `treeSel` is least under `compare` among the elements of a nonempty tree
set: comparing the chosen element with any element of the set never gives
`.gt`. -/
theorem treeSel_le {s : TreeVertexSet V} (h : s ≠ ∅) {x : V} (hx : x ∈ s) :
    compare (treeSel s) x ≠ .gt := by
  rw [treeSel_eq_minD]
  have hle := (Std.ExtTreeSet.le_minD h
    (k := s.minD default) (fallback := default)).mp (by
      simp [Std.compare_self]) x hx
  cases hcmp : compare (s.minD default) x with
  | gt => rw [hcmp] at hle; cases hle
  | lt => simp
  | eq => simp

omit [DecidableEq V] in
/-- Choice on `Std` tree sets is compatible with itself: related tree sets
have the same elements, and extensional tree sets with the same elements are
equal, so they get the same least element. This discharges the simulation's
choice hypothesis when both depth-first contexts use `Std` trees, even when
the two adjacency maps store different empty neighbourhoods. It says nothing
about classical `Finset` choice. -/
theorem choiceRel_tree_self :
    ChoiceRel (treePairGraph V).vset (treePairGraph V).vset := by
  intro s t hrel _
  have hset : {x | x ∈ s} = {x | x ∈ t} := hrel.2.2
  have hst : s = t := by
    apply Std.ExtTreeSet.ext_mem
    intro x
    exact Set.ext_iff.mp hset x
  rw [hst]

/-- Depth-first search on two observationally related `Std` graphs returns
related states: the same final stack, the same answer, and related seen sets.
The graphs may store different empty neighbourhoods; least-element choice is
what makes the stack-level statement true. -/
theorem dfs_tree_rel_of_graphRel {G H : TreeAdjMap V} {s t : V}
    (hG : GraphRel (treePairGraph V) (treePairGraph V) G H)
    (hs : s ∈ dVs ((treePairGraph V).digraphAbs G))
    (hs' : s ∈ dVs ((treePairGraph V).digraphAbs H)) :
    DFSStateRel (treeDFSContext G s t hs) (treeDFSContext H s t hs')
      ((treeDFSContext G s t hs).dfs (treeDFSContext G s t hs).initialState)
      ((treeDFSContext H s t hs').dfs
        (treeDFSContext H s t hs').initialState) :=
  dfs_rel_of_graphRel hG rfl rfl choiceRel_tree_self

omit [DecidableEq V] [Inhabited V] in
/-- A nonempty list builds a nonempty tree set. -/
theorem treeSetOfList_ne_empty {as : List V} (hne : as ≠ []) :
    treeSetOfList as ≠ ∅ := by
  cases as with
  | nil => exact absurd rfl hne
  | cons a as =>
      intro h
      have hmem : a ∈ treeSetOfList (a :: as) :=
        tree_mem_ofList.mpr (List.mem_cons_self)
      rw [h] at hmem
      simp at hmem

/-- A `Std` breadth-first context on an edge list, with sources given as a
list. The only hypothesis is that the sources are vertices of the listed
graph, so the empty source list is allowed. -/
def treeBFSContextOfEdges (l : List (V × V)) (as : List V)
    (hsrc : {x | x ∈ as} ⊆ dVs {e | e ∈ l}) :
    BFSContext V (TreeAdjMap V) (TreeVertexSet V) :=
  treeBFSContext (treeGraphOfEdges l) (treeSetOfList as)
    (by
      rw [treeGraphOfEdges_digraphAbs]
      intro x hx
      exact hsrc (tree_mem_ofList.mp hx))

/-- A `Finset` breadth-first context on the same edge list and sources,
empty source list included.  Finite keys are no longer a hypothesis,
because `finsetGraphOfEdges` only stores sources of listed edges. -/
noncomputable def finsetBFSContextOfEdges (l : List (V × V)) (as : List V)
    (hsrc : {x | x ∈ as} ⊆ dVs {e | e ∈ l}) :
    BFSContext V (V → Option (Finset V)) (Finset V) :=
  finsetBFSContext (finsetGraphOfEdges l) as.toFinset
    (finsetGraphOfEdges_finite_keys l)
    (by
      rw [finsetGraphOfEdges_digraphAbs]
      intro x hx
      exact hsrc (by simpa using hx))

/-- A `Std` depth-first context on an edge list, given that the source is a
vertex of the listed graph. -/
def treeDFSContextOfEdges (l : List (V × V)) (s t : V)
    (hs : s ∈ dVs {e | e ∈ l}) :
    DFSContext V (TreeAdjMap V) (TreeVertexSet V) :=
  treeDFSContext (treeGraphOfEdges l) s t (treeGraphOfEdges_digraphAbs l ▸ hs)

/-- A `Finset` depth-first context on the same edge list, with classical
choice and the same source hypothesis. -/
noncomputable def finsetDFSContextOfEdges (l : List (V × V)) (s t : V)
    (hs : s ∈ dVs {e | e ∈ l}) :
    DFSContext V (V → Option (Finset V)) (Finset V) :=
  finsetDFSContext (finsetGraphOfEdges l) s t
    (finsetGraphOfEdges_finite_keys l)
    (finsetGraphOfEdges_digraphAbs l ▸ hs)

variable {l : List (V × V)} {as : List V}
  {hsrc : {x | x ∈ as} ⊆ dVs {e | e ∈ l}}

/-- `Std` and `Finset` breadth-first runs on one edge list agree on the
abstract frontier, visited set, and parents DAG, empty sources included.
Breadth-first search never chooses an element, so classical `Finset`
choice does not weaken this. -/
theorem bfs_tree_finset_rel :
    BFSStateRel (treeBFSContextOfEdges l as hsrc)
      (finsetBFSContextOfEdges l as hsrc)
      ((treeBFSContextOfEdges l as hsrc).bfs
        (treeBFSContextOfEdges l as hsrc).initialState)
      ((finsetBFSContextOfEdges l as hsrc).bfs
        (finsetBFSContextOfEdges l as hsrc).initialState) := by
  apply bfs_rel_of_graph_eq
  · change (treePairGraph V).digraphAbs (treeGraphOfEdges l) =
      (finsetPairGraph V).digraphAbs (finsetGraphOfEdges l)
    rw [treeGraphOfEdges_digraphAbs, finsetGraphOfEdges_digraphAbs]
  · ext x
    unfold treeBFSContextOfEdges finsetBFSContextOfEdges treeBFSContext
      treeBFSData finsetBFSContext
    simp only [BFSData.sources, BFSData.tSet, finsetPairGraph_tSet,
      Finset.mem_coe, List.mem_toFinset]
    change x ∈ treeSetOfList as ↔ x ∈ as
    exact tree_mem_ofList

variable {s t : V} {hs : s ∈ dVs {e | e ∈ l}}

/-- Classical choice does not change the depth-first answer: the `Finset` run
and the `Std` run on one edge list return the same value. No stack-level
simulation between them is claimed, since the two choices may pick different
neighbours. -/
theorem dfs_finset_ret_eq_tree :
    ((finsetDFSContextOfEdges l s t hs).dfs
      (finsetDFSContextOfEdges l s t hs).initialState).ret =
    ((treeDFSContextOfEdges l s t hs).dfs
      (treeDFSContextOfEdges l s t hs).initialState).ret := by
  apply dfs_ret_eq_of_graph_eq <;> try rfl
  change (finsetPairGraph V).digraphAbs (finsetGraphOfEdges l) =
    (treePairGraph V).digraphAbs (treeGraphOfEdges l)
  rw [finsetGraphOfEdges_digraphAbs, treeGraphOfEdges_digraphAbs]

end ConcreteRefinement

end Cslib.Algorithms.Lean.RepresentedGraph
