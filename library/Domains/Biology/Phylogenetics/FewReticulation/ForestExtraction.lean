/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulation.CorePruning
public import Domains.Biology.Phylogenetics.FewReticulation.NetworkForest

/-!
# Extracting decorated cores from a marked network

Cutting the two incoming edges at each reticulation breaks the digraph into components. Each
ordinary vertex occurs in exactly one component tree, and its short-cut tests reduce to strict
ancestry and mark occurrence in the cores.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulation

namespace NormalExtraction
open NormalForest NormalDrawing NormalPruning Relation
open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open Digraph.SecondNeighborhood

variable {V M : Type*} [Finite V] {k : ℕ} {c : Code V k}

/-- Unary vertices in the forest are reticulation anchors and ordered parent marks. -/
abbrev Tag (k : ℕ) := Fin k ⊕ (Fin k × Fin 2)

/-- Actual vertex of a unary tag. -/
def label (c : Code V k) : Tag k → V
  | .inl i => c.ret i
  | .inr (i,j) => c.par i j

private theorem output_le (h : c.Candidate) (v : V) : outDegree c.graph v ≤ 2 := by
  by_cases e : v = c.root
  · rw [e, h.degrees.rootOut]
  · rcases h.degrees.ordinary v e with ⟨_, h0 | h2⟩ | ⟨_, h1⟩ <;> omega

private theorem ret_out (h : c.Candidate) (i : Fin k) : outDegree c.graph (c.ret i) = 1 := by
  have d : inDegree c.graph (c.ret i) = 2 := h.two.mpr ⟨i,rfl⟩
  have ne : c.ret i ≠ c.root := by
    intro eq
    rw [eq, h.degrees.rootIn] at d
    contradiction
  rcases h.degrees.ordinary _ ne with ⟨h1, -⟩ | ⟨-, h1⟩ <;> omega

private theorem graph_pair (h : c.Candidate) {u a b : V} (ea : c.graph.Adj u a)
    (eb : c.graph.Adj u b) (ne : a ≠ b) : outNeighborhood c.graph u = {a,b} := by
  symm
  exact Set.eq_of_subset_of_ncard_le (Set.pair_subset ea eb)
    (by rw [Set.ncard_pair ne]; exact output_le h u) (Set.toFinite _)

omit [Finite V] in
private theorem ret_arc (c : Code V k) (m : Fin k × Fin 2) :
    c.graph.Adj (c.par m.1 m.2) (c.ret m.1) := Or.inr ⟨m,rfl,rfl⟩

private theorem parent_children (h : c.Candidate) (m : Fin k × Fin 2) :
    ∃ w, (∀ x, c.forest.Adj (c.par m.1 m.2) x ↔ x = w) ∧
      outNeighborhood c.graph (c.par m.1 m.2) = {w, c.ret m.1} ∧ w ≠ c.ret m.1 := by
  let u := c.par m.1 m.2
  have edge : c.graph.Adj u (c.ret m.1) := ret_arc c m
  have pos : 0 < outDegree c.graph u := (Set.ncard_pos (s := outNeighborhood c.graph u)).mpr ⟨_,
    edge⟩
  obtain ⟨w, ew⟩ := h.ordinaryChild u pos.ne'
  have ne : w ≠ c.ret m.1 := fun eq => h.removed _ _ (eq ▸ ew)
  have pair := graph_pair h (Or.inl ew) edge ne
  refine ⟨w, fun x => ⟨fun ex => ?_, fun eq => eq ▸ ew⟩, pair, ne⟩
  have mem : x ∈ outNeighborhood c.graph u := Or.inl ex
  rw [pair, Set.mem_insert_iff, Set.mem_singleton_iff] at mem
  exact mem.resolve_right fun eq => h.removed _ _ (eq ▸ ex)

/-- The reticulation and parent tags together label distinct unary vertices. -/
theorem label_injective (h : c.Candidate) : Function.Injective (label c) := by
  have mixed (i : Fin k) (m : Fin k × Fin 2) : c.ret i ≠ c.par m.1 m.2 := by
    intro e
    obtain ⟨w, -, pair, ne⟩ := parent_children h m
    have one := ret_out h i
    rw [e, outDegree, pair, Set.ncard_pair ne] at one
    contradiction
  rintro (i | ⟨i,s⟩) (j | ⟨j,t⟩) e
  · exact congrArg Sum.inl (h.retInj e)
  · exact (mixed _ (j,t) e).elim
  · exact (mixed _ (i,s) e.symm).elim
  · change c.par i s = c.par j t at e
    obtain ⟨w, hw, pair, -⟩ := parent_children h (i,s)
    have mem : c.ret j ∈ outNeighborhood c.graph (c.par i s) := e ▸ ret_arc c (j,t)
    rw [pair, Set.mem_insert_iff, Set.mem_singleton_iff] at mem
    have ne : c.ret j ≠ w := fun ew => h.removed _ _ ((hw _).mpr ew)
    have ji := h.retInj (mem.resolve_left ne)
    subst j
    rw [h.parInj i e]

/-- Local consistency of a labelled drawing, canonicalized by the two child labels. -/
def Local [LinearOrder V] (c : Code V k) (v : V) : View V (Tag k) → Prop
  | .leaf => (∀ t, label c t ≠ v) ∧ ∀ x, ¬ c.forest.Adj v x
  | .unary t a => label c t = v ∧ ∀ x, c.forest.Adj v x ↔ x = a
  | .fork a b => (∀ t, label c t ≠ v) ∧ a < b ∧ ∀ x, c.forest.Adj v x ↔ x = a ∨ x = b

/-- At every vertex the cut graph gives a leaf, a unary mark, or two ordered children. -/
theorem exists_view [LinearOrder V] (h : c.Candidate) (v : V) : ∃ w, Local c v w := by
  classical
  by_cases tag : ∃ t, label c t = v
  · obtain ⟨i | m, rfl⟩ := tag
    · have count := ret_out h i
      obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp count
      obtain ⟨w, hw⟩ := h.ordinaryChild (c.ret i) (by omega)
      have only (x : V) (e : c.forest.Adj (c.ret i) x) : x = p := by
        have mem : x ∈ outNeighborhood c.graph (c.ret i) := Or.inl e
        rwa [hp] at mem
      exact ⟨.unary (.inl i) w, rfl, fun x =>
        ⟨fun ex => (only _ ex).trans (only _ hw).symm, fun eq => eq ▸ hw⟩⟩
    · obtain ⟨w, hw, -⟩ := parent_children h m
      exact ⟨.unary (.inr m) w, rfl, hw⟩
  · have none (t : Tag k) : label c t ≠ v := fun eq => tag ⟨t, eq⟩
    have edges (x : V) : c.forest.Adj v x ↔ x ∈ outNeighborhood c.graph v := by
      refine ⟨Or.inl, ?_⟩
      rintro (e | ⟨m, eq, -⟩)
      · exact e
      · exact (none (.inr m) eq.symm).elim
    have counts : outDegree c.graph v = 0 ∨ outDegree c.graph v = 2 := by
      by_cases eq : v = c.root
      · exact .inr (eq ▸ h.degrees.rootOut)
      · rcases h.degrees.ordinary v eq with ⟨-, hv⟩ | ⟨hv, -⟩
        · exact hv
        · obtain ⟨i, hi⟩ := h.two.mp hv
          exact (none (.inl i) hi).elim
    rcases counts with zero | two
    · exact ⟨.leaf, none, fun x e =>
        (Set.ncard_pos (s := outNeighborhood c.graph v)).2 ⟨x, (edges x).1 e⟩ |>.ne' zero⟩
    · obtain ⟨a, b, ne, pair⟩ := Set.ncard_eq_two.mp two
      have iffPair (x : V) : c.forest.Adj v x ↔ x = a ∨ x = b := by
        rw [edges, pair, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact ⟨.fork a b, none, lt, iffPair⟩
      · exact ⟨.fork b a, none, gt, fun x => (iffPair x).trans or_comm⟩

/-- Choose the canonical unary/binary presentation at each vertex of an admissible code. -/
noncomputable def view [LinearOrder V] (h : c.Candidate) (v : V) : View V (Tag k) :=
  Classical.choose (exists_view h v)

/-- The chosen local view has the original parent mark and the original forest edges. -/
theorem view_spec [LinearOrder V] (h : c.Candidate) (v : V) : Local c v (view h v) :=
  Classical.choose_spec (exists_view h v)

/-- The drawing's edge relation is the original forest adjacency, not just an isomorphic copy. -/
theorem edge_eq [LinearOrder V] (h : c.Candidate) : Edge (view h) = c.forest.Adj := by
  funext u v
  apply propext
  have spec := view_spec h u
  cases eq : view h u with
  | leaf =>
    rw [eq] at spec
    simp only [Edge, eq, View.Has, false_iff]
    exact spec.2 v
  | unary m w => rw [eq] at spec; simpa only [Edge, eq, View.Has] using (spec.2 v).symm
  | fork a b => rw [eq] at spec; simpa only [Edge, eq, View.Has] using (spec.2.2 v).symm

/-- Dropping the anchor vertex from each reticulation component leaves only parent marks. -/
noncomputable def ordinaryView [LinearOrder V] (h : c.Candidate) (v : V) : View V (Fin k × Fin 2) :=
  match view h v with
  | .leaf | .unary (.inl _) _ => .leaf
  | .unary (.inr m) w => .unary m w
  | .fork a b => .fork a b

private theorem ordinary_edge [LinearOrder V] (h : c.Candidate) {v w : V} :
    Edge (ordinaryView h) v w ↔ c.forest.Adj v w ∧ ¬ IsReticulation c.graph v := by
  have spec := view_spec h v
  cases e : view h v with
  | leaf =>
    rw [e] at spec
    simp [Edge, ordinaryView, e, View.Has, spec.2 w]
  | unary t a =>
    rw [e] at spec
    rcases t with i | m
    · have hv := h.two.mpr ⟨i,spec.1⟩
      simp [Edge, ordinaryView, e, View.Has, hv]
    · have hv : ¬ IsReticulation c.graph v := by
        rintro hr
        obtain ⟨i, hi⟩ := h.two.mp hr
        have eq := label_injective h (show label c (.inl i) = label c (.inr m) from hi.trans
          spec.1.symm)
        contradiction
      simp [Edge, ordinaryView, e, View.Has, spec.2 w, hv]
  | fork a b =>
    rw [e] at spec
    have hv : ¬ IsReticulation c.graph v := fun hr => by
      obtain ⟨i, hi⟩ := h.two.mp hr
      exact spec.1 (.inl i) hi
    simp [Edge, ordinaryView, e, View.Has, spec.2.2 w, hv]

private theorem forest_target (h : c.Candidate) {a b : V} (e : c.forest.Adj a b) :
    ¬ IsReticulation c.graph b := by
  rw [← h.cut_eq] at e
  exact e.2

private theorem ordinary_reach [LinearOrder V] (h : c.Candidate) {a b : V}
    (ha : ¬ IsReticulation c.graph a) :
    ReflTransGen (Edge (ordinaryView h)) a b ↔ ReflTransGen c.forest.Adj a b := by
  constructor
  · exact ReflTransGen.mono (fun u v e => ((ordinary_edge h (v := u) (w := v)).mp e).1) _ _
  · intro reach
    suffices ReflTransGen (Edge (ordinaryView h)) a b ∧ ¬ IsReticulation c.graph b from this.1
    induction reach with
    | refl => exact ⟨.refl, ha⟩
    | tail _ e ih => exact ⟨ih.1.tail ((ordinary_edge h).mpr ⟨e, ih.2⟩), forest_target h e⟩

/-- Ordinary child expansion is well founded. -/
theorem drawingWF [LinearOrder V] (h : c.Candidate) :
    WellFounded (fun x y => Edge (ordinaryView h) y x) := by
  let reverse : Digraph V := ⟨fun x y => Edge (ordinaryView h) y x⟩
  apply (Digraph.isAcyclic_iff_wellFounded (G := reverse)).mp
  intro v cyc
  have cy := transGen_swap.mp (show TransGen (Function.swap (Edge (ordinaryView h))) v v from cyc)
  exact h.forestDAG v (TransGen.mono (fun a b e => ((ordinary_edge h (v := a) (w := b)).mp
    e).1) _ _ cy)

/-- A reticulation anchor has exactly one ordinary child. -/
theorem anchor_child (h : c.Candidate) (i : Fin k) :
    ∃ w, ∀ x, c.forest.Adj (c.ret i) x ↔ x = w := by
  obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp (ret_out h i)
  obtain ⟨w, hw⟩ := h.ordinaryChild (c.ret i) (by rw [ret_out h]; decide)
  have eq (x : V) (ex : c.forest.Adj (c.ret i) x) : x = p := by
    have mem : x ∈ outNeighborhood c.graph (c.ret i) := Or.inl ex
    rwa [hp] at mem
  exact ⟨w, fun x => ⟨fun e => (eq x e).trans (eq w hw).symm, fun e => e ▸ hw⟩⟩

/-- Component roots after removing the reticulation anchors. -/
noncomputable def start (h : c.Candidate) : Option (Fin k) → V
  | none => c.root
  | some i => Classical.choose (anchor_child h i)

private theorem child_iff (h : c.Candidate) {i : Fin k} {x : V} :
    c.forest.Adj (c.ret i) x ↔ x = start h (some i) := Classical.choose_spec (anchor_child h i) x

/-- The starting vertex after removal of an anchor is not a reticulation. -/
theorem start_ordinary (h : c.Candidate) (j : Option (Fin k)) :
    ¬ IsReticulation c.graph (start h j) := by
  cases j with
  | none => change inDegree c.graph c.root ≠ 2; rw [h.degrees.rootIn]; decide
  | some i => exact forest_target h ((child_iff h (i := i)).mpr rfl)

/-- The canonical packed forest extracted from the actual graph, with its vertex labels intact. -/
noncomputable def component [LinearOrder V] (h : c.Candidate) (j : Option (Fin k)) :
    Packed V (Fin k × Fin 2) := pack (treeAt (ordinaryView h) (drawingWF h) (start h j))

/-- Reattaching each packed component yields the original ordered tree at its original root. -/
theorem component_spec [LinearOrder V] (h : c.Candidate) (j : Option (Fin k)) :
    root (unpack (component h j)) = start h j ∧ Fits (ordinaryView h) (unpack (component h j)) := by
  rw [component, unpack_pack]
  exact treeAt_spec _ _ _

private theorem mem_component [LinearOrder V] {h : c.Candidate} {j : Option (Fin k)} {x : V} :
    x ∈ vertices (unpack (component h j)) ↔ ReflTransGen c.forest.Adj (start h j) x := by
  rw [mem_vertices (component_spec h j).2, (component_spec h j).1]
  exact ordinary_reach h (start_ordinary h j)

/-- Index the roots of cut components by the original root or a reticulation. -/
noncomputable def anchor (h : c.Candidate) : Option (Fin k) ≃
    {v // v = c.root ∨ IsReticulation c.graph v} :=
  Equiv.ofBijective (fun j => match j with
    | none => ⟨c.root, Or.inl rfl⟩
    | some i => ⟨c.ret i, Or.inr (h.two.mpr ⟨i,rfl⟩)⟩) ⟨by
      rintro (_ | i) (_ | j) eq
      · rfl
      · exact (start_ordinary h none (h.two.mpr ⟨j,(congrArg Subtype.val eq).symm⟩)).elim
      · exact (start_ordinary h none (h.two.mpr ⟨i,congrArg Subtype.val eq⟩)).elim
      · exact congrArg some (h.retInj (congrArg Subtype.val eq)), by
      rintro ⟨v, eq | ret⟩
      · exact ⟨none, Subtype.ext eq.symm⟩
      · obtain ⟨i, hi⟩ := h.two.mp ret
        exact ⟨some i, Subtype.ext hi⟩⟩

private theorem mem_iff_anchor [LinearOrder V] {h : c.Candidate} {j : Option (Fin k)}
    {x : V} (hx : ¬ IsReticulation c.graph x) : x ∈ vertices (unpack (component h j)) ↔
      ReflTransGen (cut c.graph).Adj (anchor h j).1 x := by
  rw [h.cut_eq, mem_component]
  cases j with
  | none => rfl
  | some i =>
    change _ ↔ ReflTransGen c.forest.Adj (c.ret i) x
    rw [ReflTransGen.cases_head_iff (a := c.ret i)]
    constructor
    · exact fun e => Or.inr ⟨_, (child_iff h (i := i)).mpr rfl, e⟩
    · rintro (eq | ⟨w, hw, path⟩)
      · exact (hx (h.two.mpr ⟨i,eq⟩)).elim
      · exact (child_iff h (i := i) (x := w)).mp hw ▸ path

/-- Every non-reticulation label occurs in exactly one reattached component. -/
theorem unique_component [LinearOrder V] (h : c.Candidate) {v : V} (hv : ¬ IsReticulation
  c.graph v) :
    ∃! j, v ∈ vertices (unpack (component h j)) := by
  obtain ⟨q, hq, uq⟩ := unique_cut_root h.network v
  refine ⟨(anchor h).symm q, (mem_iff_anchor (h := h) hv).2 (by simpa using hq), ?_⟩
  intro j hj
  apply (anchor h).injective
  rw [Equiv.apply_symm_apply]
  exact uq _ ((mem_iff_anchor (h := h) (j := j) hv).1 hj)

/-- A reticulation anchor is not duplicated inside a component. -/
theorem ordinary_of_mem [LinearOrder V] (h : c.Candidate) {j : Option (Fin k)} {v : V}
    (hv : v ∈ vertices (unpack (component h j))) : ¬ IsReticulation c.graph v := by
  rcases reflTransGen_iff_eq_or_transGen.mp ((mem_component (h := h) (j := j)).mp hv) with eq | path
  · exact eq ▸ start_ordinary h j
  · obtain ⟨_, -, e⟩ := TransGen.tail'_iff.mp path
    exact forest_target h e

/-- The reattached component contains no repeated vertex labels. -/
theorem component_nodup [LinearOrder V] (h : c.Candidate) (j : Option (Fin k)) :
    (vertices (unpack (component h j))).Nodup := by
  apply nodup_vertices (h := (component_spec h j).2)
  · intro u cyc
    exact h.forestDAG _ (TransGen.mono (fun a b e => ((ordinary_edge h (v := a) (w := b)).mp
      e).1) _ _ cyc)
  · intro a b v ea eb
    have ma := ((ordinary_edge h (v := a) (w := v)).1 ea).1
    have mb := ((ordinary_edge h (v := b) (w := v)).1 eb).1
    by_contra ne
    exact forest_target h ma (reticulation_of_parents h.network (.inl ma) (.inl mb) ne)
  · intro v a b eq
    have spec := view_spec h v
    unfold ordinaryView at eq
    split at eq <;> try contradiction
    rename_i l r e
    rw [e] at spec
    cases eq
    exact spec.2.1.ne

private theorem par_ordinary (h : c.Candidate) (m : Fin k × Fin 2) :
    ¬ IsReticulation c.graph (c.par m.1 m.2) := by
  intro hr
  obtain ⟨i, hi⟩ := h.two.mp hr
  have eq := label_injective h (show label c (.inl i) = label c (.inr m) from hi)
  contradiction

private theorem mark_at [LinearOrder V] (h : c.Candidate) {m : Fin k × Fin 2} {x : V} :
    MarkAt (ordinaryView h) m x ↔ c.par m.1 m.2 = x := by
  have spec := view_spec h x
  cases eq : view h x with
  | leaf =>
    rw [eq] at spec
    have away : c.par m.1 m.2 ≠ x := spec.1 (.inr m)
    simp [MarkAt, ordinaryView, eq, away]
  | fork a b =>
    rw [eq] at spec
    have away : c.par m.1 m.2 ≠ x := spec.1 (.inr m)
    simp [MarkAt, ordinaryView, eq, away]
  | unary t a =>
    rw [eq] at spec
    have key : c.par m.1 m.2 = x ↔ (.inr m : Tag k) = t := by
      change label c (.inr m) = x ↔ _
      rw [← spec.1, (label_injective h).eq_iff]
    rcases t with i | j <;> simp [MarkAt, ordinaryView, eq, key, eq_comm]

private theorem ordinary_positive [LinearOrder V] (h : c.Candidate) {a b : V}
    (ha : ¬ IsReticulation c.graph a) :
    TransGen (Edge (ordinaryView h)) a b ↔ TransGen c.forest.Adj a b := by
  constructor
  · exact TransGen.mono (fun u v e => ((ordinary_edge h (v := u) (w := v)).mp e).1) _ _
  · intro path
    obtain ⟨w, ew, reach⟩ := TransGen.head'_iff.mp path
    exact TransGen.head'_iff.mpr ⟨w, (ordinary_edge h).mpr ⟨ew, ha⟩,
      (ordinary_reach h (forest_target h ew)).mpr reach⟩

private theorem occurs_component [LinearOrder V] {h : c.Candidate} {j : Option (Fin k)}
    {m : Fin k × Fin 2} : (packedSignature (component h j)).occurs m ↔
      c.par m.1 m.2 ∈ vertices (unpack (component h j)) := by
  rw [← unpack_signature, occurs_iff (component_spec h j).2 (m := m)]
  simp_rw [mark_at]
  rw [mem_vertices (component_spec h j).2]
  simp

private theorem before_component [LinearOrder V] {h : c.Candidate} {a b : Fin k × Fin 2} :
    (∃ j, (packedSignature (component h j)).before a b) ↔
      TransGen c.forest.Adj (c.par a.1 a.2) (c.par b.1 b.2) := by
  simp_rw [← unpack_signature, fun j => before_iff (component_spec h j).2 (i := a) (j := b),
    mark_at h]
  constructor
  · rintro ⟨j, x, -, rfl, y, path, rfl⟩
    exact (ordinary_positive h (par_ordinary h a)).mp path
  · intro path
    obtain ⟨j, mem, -⟩ := unique_component h (par_ordinary h a)
    exact ⟨j, _, mem, rfl, _, (ordinary_positive h (par_ordinary h a)).mpr path, rfl⟩

private theorem tag_follows [LinearOrder V] (h : c.Candidate) {a b : Fin k × Fin 2} :
    (packedSignature (component h (some a.1))).occurs b ↔
      ReflTransGen c.forest.Adj (c.ret a.1) (c.par b.1 b.2) := by
  rw [occurs_component, mem_iff_anchor (h := h) (par_ordinary h b), h.cut_eq]
  rfl

/-- Reachability between two parent marks computed from reduced cores only. -/
def coreBetween (sig : Option (Fin k) → Signature (Fin k × Fin 2)) (a b : Fin k × Fin 2) : Prop :=
  (∃ j, (sig j).before a b) ∨ ∃ i l, (a = i ∨ ∃ j, (sig j).before a i) ∧
    ReflTransGen (fun x y : Fin k × Fin 2 => (sig (some x.1)).occurs y) i l ∧
    (sig (some l.1)).occurs b

/-- Pruning preserves and reflects the full shortcut test, including paths that cross components. -/
theorem coreBetween_iff [LinearOrder V] (h : c.Candidate) {a b : Fin k × Fin 2} :
    coreBetween (fun j => packedSignature (component h j)) a b ↔
      between c.forest (fun i : Fin k × Fin 2 => c.par i.1 i.2) (fun i => c.ret i.1)
        (c.par a.1 a.2) (c.par b.1 b.2) := by
  have parEq (u v : Fin k × Fin 2) : c.par u.1 u.2 = c.par v.1 v.2 ↔ u = v := by
    change label c (.inr u) = label c (.inr v) ↔ _
    rw [(label_injective h).eq_iff, Sum.inr.injEq]
  simp only [coreBetween, between, before_component, tag_follows]
  have path (i : Fin k × Fin 2) : ReflTransGen c.forest.Adj (c.par a.1 a.2) (c.par i.1 i.2) ↔
      a = i ∨ TransGen c.forest.Adj (c.par a.1 a.2) (c.par i.1 i.2) := by
    rw [reflTransGen_iff_eq_or_transGen, parEq, eq_comm (a := i)]
  simp only [path]
  rfl

/-- A labelled decorated-forest presentation: the `k` anchor labels and the `k+1` packed trees. -/
abbrev Payload (V : Type*) (k : ℕ) :=
  (Fin k → V) × (Option (Fin k) → Packed V (Fin k × Fin 2))

/-- Extract the reduced cores, all their decorations and the separate anchor labels. -/
noncomputable def extract [LinearOrder V] (p : {c : Code V k // c.Candidate}) : Payload V k :=
  (p.1.ret, component p.2)

omit [Finite V] in
private theorem records_agree {d e : V → View V M} {t : Tree V M} (fit : Fits d t)
    (fit' : Fits e t) {v : V} (hv : v ∈ vertices t) : d v = e v := by
  rw [← map_records] at hv
  obtain ⟨⟨u,w⟩, hw, rfl⟩ := List.mem_map.mp hv
  exact (record_spec t fit hw).trans (record_spec t fit' hw).symm

/-- Extraction loses no data: the packed trees and anchors determine the original feasible code. -/
theorem extract_injective [LinearOrder V] : Function.Injective (extract (V := V) (k := k)) := by
  rintro ⟨c, hc⟩ ⟨d, hd⟩ hp
  have hr : c.ret = d.ret := congrArg Prod.fst hp
  have same (j) : unpack (component hc j) = unpack (component hd j) :=
    congrArg unpack (congrFun (congrArg Prod.snd hp) j)
  have starts (j) : start hc j = start hd j := by
    rw [← (component_spec hc j).1, same, (component_spec hd j).1]
  have ret (x) : IsReticulation c.graph x ↔ IsReticulation d.graph x := by rw [hc.two, hd.two, hr]
  have views (v) (hv : ¬ IsReticulation c.graph v) : ordinaryView hc v = ordinaryView hd v := by
    obtain ⟨j, mem, -⟩ := unique_component hc hv
    have fit := (component_spec hc j).2
    rw [same] at fit mem
    exact records_agree fit (component_spec hd j).2 mem
  apply Subtype.ext
  apply Code.ext
  · ext u v
    by_cases hu : IsReticulation c.graph u
    · obtain ⟨i, rfl⟩ := hc.two.mp hu
      rw [child_iff hc, congrFun hr i, child_iff hd, starts]
    · have eq : Edge (ordinaryView hc) u v ↔ Edge (ordinaryView hd) u v := by
        simp only [Edge, views u hu]
      simpa only [ordinary_edge, hu, mt (ret u).mpr hu, not_false_eq_true, and_true] using eq
  · exact starts none
  · exact hr
  · funext i s
    let m : Fin k × Fin 2 := (i,s)
    have his : MarkAt (ordinaryView hc) m (c.par i s) := (mark_at hc (m := m)).mpr rfl
    have eq := views _ (par_ordinary hc m)
    unfold MarkAt at his
    rw [eq] at his
    exact ((mark_at hd (m := m)).mp his).symm

/-- A position is either an anchor or a vertex position in exactly one component. -/
abbrev Position [LinearOrder V] (h : c.Candidate) :=
  Fin k ⊕ Σ j, Fin (vertices (unpack (component h j))).length

/-- Position lookup is a bijection onto the **original** vertex labels. -/
noncomputable def labelsEquiv [LinearOrder V] (h : c.Candidate) : Position h ≃ V := by
  let vs j := vertices (unpack (component h j))
  let f : Position h → V := Sum.elim c.ret (fun ⟨j,i⟩ => (vs j).get i)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro (a | ⟨j,i⟩) (b | ⟨l,t⟩) eq
    · exact congrArg Sum.inl (h.retInj eq)
    · exact (ordinary_of_mem h ((vs l).get_mem t) (h.two.mpr ⟨a,eq⟩)).elim
    · exact (ordinary_of_mem h ((vs j).get_mem i) (h.two.mpr ⟨b,eq.symm⟩)).elim
    · change (vs j).get i = (vs l).get t at eq
      have same := unique_component h (ordinary_of_mem h ((vs j).get_mem i))
      have jl := same.unique ((vs j).get_mem i) (eq ▸ (vs l).get_mem t)
      subst l
      have it := (component_nodup h j).get_inj_iff.mp eq
      subst t
      rfl
  · intro v
    by_cases hv : IsReticulation c.graph v
    · obtain ⟨i, hi⟩ := h.two.mp hv
      exact ⟨.inl i, hi⟩
    · obtain ⟨j, mem, -⟩ := unique_component h hv
      obtain ⟨i, hi, eq⟩ := List.getElem_of_mem mem
      exact ⟨.inr ⟨j, ⟨i, hi⟩⟩, eq⟩

/-- Exactly `n` vertex labels survive extraction to the anchors and the decorated cores. -/
theorem size_preserved {n k : ℕ} {c : Code (Fin n) k} (h : c.Candidate) :
    k + ∑ j, (vertices (unpack (component h j))).length = n := by
  classical
  simpa only [Position, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin] using
    Fintype.card_congr (labelsEquiv h)

/-- An ordered parent label is not a reticulation anchor. -/
theorem parent_ordinary (h : c.Candidate) (m : Fin k × Fin 2) :
    ¬ IsReticulation c.graph (c.par m.1 m.2) := par_ordinary h m

/-- A mark of the ordinary drawing denotes the original parent vertex. -/
theorem markAt_iff [LinearOrder V] (h : c.Candidate) {m : Fin k × Fin 2} {v : V} :
    MarkAt (ordinaryView h) m v ↔ c.par m.1 m.2 = v := mark_at h (m := m) (x := v)

/-- The ordinary drawing omits exactly the edges out of reticulation anchors. -/
theorem ordinaryEdge_iff [LinearOrder V] (h : c.Candidate) {v w : V} :
    Edge (ordinaryView h) v w ↔ c.forest.Adj v w ∧ ¬ IsReticulation c.graph v := ordinary_edge
      h (v := v) (w := w)

/-- The original anchor leads to the root of its packed component. -/
theorem anchorChild_iff (h : c.Candidate) {i : Fin k} {x : V} :
    c.forest.Adj (c.ret i) x ↔ x = start h (some i) := child_iff h (i := i) (x := x)

/-- For an acyclic tree-child candidate, normality is decided by the undecorated cores alone. -/
theorem feasible_iff_core [LinearOrder V] (h : c.Candidate) : c.Feasible ↔ ∀ i s t, s ≠ t →
    ¬ coreBetween (fun j => packedSignature (component h j)) (i,s) (i,t) := by
  constructor
  · intro ok i s t ne hp
    exact ok.separate i s t ne ((coreBetween_iff h).mp hp)
  · intro noShortcut
    exact ⟨h, fun i s t ne hp => noShortcut i s t ne ((coreBetween_iff h).mpr hp)⟩

/-- The relation between restored-edge indices computed from component occurrences is acyclic. -/
theorem acyclic_component_indices [LinearOrder V] (h : c.Candidate) (i) :
    ¬ TransGen (fun a b : Fin k × Fin 2 => (packedSignature (component h (some a.1))).occurs b)
      i i :=
  fun path => h.indexDAG i (TransGen.mono (fun a b e => (tag_follows h (a := a) (b := b)).mp e)
    _ _ path)

end NormalExtraction

namespace NormalReassembly
open NormalPruning NormalDrawing NormalExtraction NormalForest Relation
open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts

variable {V : Type*} {k : ℕ}

/-- Ordinary tree rooted at a component slot. -/
def tree (p : Payload V k) (j : Option (Fin k)) := unpack (p.2 j)

/-- A parent mark explicitly occurs at this vertex in one of the reattached components. -/
def ParentAt (p : Payload V k) (m : Fin k × Fin 2) (v : V) : Prop :=
  ∃ j w, (v, View.unary m w) ∈ records (tree p j)

/-- Locate the parent of a restored edge. The fallback affects only malformed payloads. -/
noncomputable def parent (p : Payload V k) (m : Fin k × Fin 2) : V := by
  classical
  exact if h : ∃ v, ParentAt p m v then Classical.choose h else root (tree p none)

/-- Reattachment uses ordinary tree arcs and then joins each anchor to its component root. -/
def forest (p : Payload V k) : Digraph V where
  Adj u v := (∃ j, (u,v) ∈ arcs (tree p j)) ∨ ∃ i, u = p.1 i ∧ v = root (tree p (some i))

/-- Decode the field data of the marked forest, without assuming graph validity. -/
noncomputable def reattach (p : Payload V k) : Code V k where
  forest := forest p
  root := root (tree p none)
  ret := p.1
  par i s := parent p (i,s)

/-- A mark recorded in the extracted trees identifies exactly its assigned graph parent. -/
theorem parentAt_extract [Finite V] [LinearOrder V] {c : Code V k} (h : c.Candidate)
    {m : Fin k × Fin 2} {v : V} : ParentAt (extract ⟨c,h⟩) m v ↔ c.par m.1 m.2 = v := by
  constructor
  · rintro ⟨j,w, hw⟩
    have he := record_spec _ (component_spec h j).2 hw
    exact (markAt_iff h (m := m) (v := v)).1 ⟨w,he⟩
  · rintro rfl
    obtain ⟨j,hj,-⟩ := unique_component h (parent_ordinary h m)
    rw [← map_records] at hj
    obtain ⟨⟨u,w⟩, hw, hu⟩ := List.mem_map.mp hj
    change u = c.par m.1 m.2 at hu
    subst u
    have he := record_spec _ (component_spec h j).2 hw
    obtain ⟨child, hc⟩ := (markAt_iff h (m := m)).mpr rfl
    exact ⟨j,child, (he.symm.trans hc) ▸ hw⟩

/-- Explicitly reattaching an extracted payload recovers every original forest edge, anchor
and numbered parent, not merely the isomorphism class or a cardinality. -/
theorem reattach_extract [Finite V] [LinearOrder V] {c : Code V k} (h : c.Candidate) :
    reattach (extract ⟨c,h⟩) = c := by
  apply Code.ext
  · ext u v
    change ((∃ j, (u,v) ∈ arcs (unpack (component h j))) ∨
      ∃ i, u = c.ret i ∧ v = root (unpack (component h (some i)))) ↔ c.forest.Adj u v
    constructor
    · rintro (⟨j, hj⟩ | ⟨i,rfl,rfl⟩)
      · have edge := ((mem_arcs (component_spec h j).2).mp hj).2
        exact ((ordinaryEdge_iff h (v := u) (w := v)).mp edge).1
      · exact (anchorChild_iff h (i := i)).mpr (component_spec h _).1
    · intro edge
      by_cases hu : IsReticulation c.graph u
      · obtain ⟨i,rfl⟩ := h.two.mp hu
        exact .inr ⟨i, rfl, ((anchorChild_iff h (i := i)).mp edge).trans (component_spec h
          _).1.symm⟩
      · obtain ⟨j,hj,-⟩ := unique_component h hu
        exact .inl ⟨j, (mem_arcs (component_spec h j).2).mpr
          ⟨hj, (ordinaryEdge_iff h).mpr ⟨edge,hu⟩⟩⟩
  · exact (component_spec h none).1
  · rfl
  · funext i s
    change parent (extract ⟨c,h⟩) (i,s) = _
    have ex : ∃ v, ParentAt (extract ⟨c,h⟩) (i,s) v := ⟨_, (parentAt_extract h (m := (i,
      s))).mpr rfl⟩
    simp only [parent, dite_eq_left ex]
    exact ((parentAt_extract h (m := (i,s))).mp (Classical.choose_spec ex)).symm

end NormalReassembly

end Domains.Biology.Phylogenetics.FewReticulation
