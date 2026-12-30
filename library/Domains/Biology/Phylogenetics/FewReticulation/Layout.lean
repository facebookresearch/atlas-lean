/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulation.ForestExtraction

/-!
# Realization of decorated normal-network cores

Label and mark uniqueness, the child order and the finite core incidence tests characterize the
payloads which assemble to normal network presentations.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulation

namespace NormalLayout
open NormalReassembly NormalPruning NormalDrawing NormalExtraction NormalForest Relation

variable {V M : Type*} {k : ℕ} {p : Payload V k}

/-- Independent validity conditions on a labelled decoration, before testing cycles and shortcuts.
-/
structure Layout [LinearOrder V] (p : Payload V k) : Prop where
  /-- The anchor labels are distinct. -/
  anchors : Function.Injective p.1
  /-- Each component is singly labelled. -/
  nodup (j) : (vertices (tree p j)).Nodup
  /-- Anchor labels are not spent on ordinary vertices. -/
  nonanchor (j i) : p.1 i ∉ vertices (tree p j)
  /-- The ordinary components have disjoint vertex sets. -/
  disjoint {v j l} : v ∈ vertices (tree p j) → v ∈ vertices (tree p l) → j = l
  /-- All available vertex labels are used. -/
  covers (v : V) : (∃ i, p.1 i = v) ∨ ∃ j, v ∈ vertices (tree p j)
  /-- Each ordered parent mark occurs at exactly one labelled vertex. -/
  marks (m) : ∃! v, ParentAt p m v
  /-- Canonical order of the children in the labelled presentation. -/
  ordered {j v a b} : (v,View.fork a b) ∈ records (tree p j) → a < b

/-- An ordinary vertex record in one of the component trees. -/
def Row (p : Payload V k) (v : V) (w : View V (Fin k × Fin 2)) :=
  ∃ j, (v, w) ∈ records (tree p j)

private theorem mem_of_row {v w j} (hw : (v, w) ∈ records (tree p j)) :
    v ∈ vertices (tree p j) := by
  rw [← map_records]
  exact List.mem_map.mpr ⟨(v,w), hw, rfl⟩

private theorem unique_row [LinearOrder V] (h : Layout p) {v w z}
    (hw : Row p v w) (hz : Row p v z) : w = z := by
  obtain ⟨j,hj⟩ := hw
  obtain ⟨l,hl⟩ := hz
  obtain rfl := h.disjoint (mem_of_row hj) (mem_of_row hl)
  have nd : ((records (tree p j)).map Prod.fst).Nodup := map_records _ ▸ h.nodup _
  exact congrArg Prod.snd (List.inj_on_of_nodup_map nd hj hl rfl)

/-- Recover the ordinary drawing from stored vertex records. Anchors get no ordinary outgoing arcs.
-/
noncomputable def draw (p : Payload V k) (v : V) : View V (Fin k × Fin 2) := by
  classical
  exact if h : ∃ w, Row p v w then Classical.choose h else .leaf

private theorem draw_row [LinearOrder V] (h : Layout p) {v w} (rw : Row p v w) : draw p v = w := by
  have ex : ∃ s, Row p v s := ⟨_, rw⟩
  simp only [draw, dite_eq_left ex]
  exact unique_row h (Classical.choose_spec ex) rw

private theorem fits_of_records {T : Tree V M} {d : V → View V M}
    (h : ∀ x w, (x, w) ∈ records T → d x = w) : Fits d T := by
  induction T with
  | leaf v => exact h v _ (List.mem_singleton_self _)
  | mark v m t ih =>
    exact ⟨h _ _ List.mem_cons_self, ih (fun x w hw => h _ _ (List.mem_cons_of_mem _ hw))⟩
  | fork v l r hl hr =>
    exact ⟨h _ _ List.mem_cons_self,
      hl (fun x w hw => h _ _ (List.mem_cons_of_mem _ (List.mem_append_left _ hw))),
      hr (fun x w hw => h _ _ (List.mem_cons_of_mem _ (List.mem_append_right _ hw)))⟩

/-- Decoding the local child tables agrees with all of the input trees. -/
theorem draw_fits [LinearOrder V] (h : Layout p) (j) : Fits (draw p) (tree p j) :=
  fits_of_records fun _ _ hw => draw_row h ⟨j,hw⟩

private theorem draw_anchor [LinearOrder V] (h : Layout p) (i) : draw p (p.1 i) = .leaf := by
  have no : ¬ ∃ w, Row p (p.1 i) w := fun ⟨_,j,hw⟩ => h.nonanchor j i (mem_of_row hw)
  simp [draw, no]

private theorem edge_ordinary [LinearOrder V] (h : Layout p) {a b} :
    Edge (draw p) a b ↔ ∃ j, (a,b) ∈ arcs (tree p j) := by
  constructor
  · intro edge
    rcases h.covers a with ⟨i,rfl⟩ | ⟨j,hj⟩
    · simp [Edge, draw_anchor h, View.Has] at edge
    · exact ⟨j, (mem_arcs (draw_fits h j)).mpr ⟨hj, edge⟩⟩
  · rintro ⟨j,hj⟩
    exact ((mem_arcs (draw_fits h j)).mp hj).2

private theorem root_mem (t : Tree V M) : root t ∈ vertices t := by cases t <;> simp [root,
  vertices]

private theorem ordinary_target [LinearOrder V] (h : Layout p) {a b}
    (e : Edge (draw p) a b) : ∃ j, b ∈ vertices (tree p j) := by
  obtain ⟨j,hj⟩ := (edge_ordinary h).mp e
  exact ⟨j, by rw [vertices_eq_targets]; exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,hj,rfl⟩)⟩

private theorem no_root_target [LinearOrder V] (h : Layout p) {a j} :
    ¬ Edge (draw p) a (root (tree p j)) := by
  intro e
  obtain ⟨l,hl⟩ := (edge_ordinary h).mp e
  have inTail := List.mem_map_of_mem (f := Prod.snd) hl
  have loc : root (tree p j) ∈ vertices (tree p l) := by
    rw [vertices_eq_targets]
    exact List.mem_cons_of_mem _ inTail
  obtain rfl := h.disjoint loc (root_mem _)
  have nd := h.nodup l
  rw [vertices_eq_targets, List.nodup_cons] at nd
  exact nd.1 inTail

private theorem ordinary_parent [LinearOrder V] (h : Layout p) {v j} (mem : v ∈ vertices (tree p j))
    (ne : v ≠ root (tree p j)) : ∃! a, Edge (draw p) a v := by
  rw [vertices_eq_targets, List.mem_cons] at mem
  obtain ⟨⟨a,b⟩, hab, hb⟩ := List.mem_map.mp (mem.resolve_left ne)
  change b = v at hb
  subst b
  refine ⟨a, (edge_ordinary h).2 ⟨j, hab⟩, ?_⟩
  intro a' ea'
  obtain ⟨l, hl⟩ := (edge_ordinary h).1 ea'
  have inJ : v ∈ vertices (tree p j) := by
    rw [vertices_eq_targets]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := Prod.snd) hab)
  have inL : v ∈ vertices (tree p l) := by
    rw [vertices_eq_targets]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := Prod.snd) hl)
  obtain rfl := h.disjoint inJ inL
  have nd := h.nodup j
  rw [vertices_eq_targets, List.nodup_cons] at nd
  exact congrArg Prod.fst (List.inj_on_of_nodup_map nd.2 hl hab rfl)

variable [LinearOrder V]

private theorem parent_present (h : Layout p) (m) : ParentAt p m (parent p m) := by
  have ex := (h.marks m).exists
  simpa only [parent, dite_eq_left ex] using Classical.choose_spec ex

private theorem mark_draw (h : Layout p) {m v} : MarkAt (draw p) m v ↔ parent p m = v := by
  constructor
  · rintro ⟨w, hv⟩
    rcases h.covers v with ⟨i,rfl⟩ | ⟨j, mem⟩
    · rw [draw_anchor h] at hv
      contradiction
    · rw [← map_records] at mem
      obtain ⟨⟨u,a⟩, row, eq⟩ := List.mem_map.mp mem
      subst v
      have key := record_spec _ (draw_fits h j) row
      exact (h.marks m).unique (parent_present h m) ⟨j,w,(key.symm.trans hv) ▸ row⟩
  · rintro rfl
    obtain ⟨j,w,row⟩ := parent_present h m
    exact ⟨w, record_spec _ (draw_fits h j) row⟩

private theorem parent_inj (h : Layout p) : Function.Injective (parent p) := by
  intro a b eq
  obtain ⟨wa,ha⟩ := (mark_draw h (m := a)).2 rfl
  obtain ⟨wb,hb⟩ := (mark_draw h (m := b)).2 rfl
  rw [eq, hb] at ha
  injection ha with he
  exact he.symm

private theorem nonanchor_parent (h : Layout p) (i m) : p.1 i ≠ parent p m := by
  intro eq
  obtain ⟨j, w, row⟩ := parent_present h m
  exact h.nonanchor j i (eq ▸ mem_of_row row)

private theorem start_ne (h : Layout p) (i j) : p.1 i ≠ root (tree p j) :=
  fun eq => h.nonanchor j i (eq ▸ root_mem _)

private theorem start_inj (h : Layout p) : Function.Injective (fun j => root (tree p j)) :=
  fun i j eq => h.disjoint (root_mem (tree p i)) (by
    rw [show root (tree p i) = root (tree p j) from eq]
    exact root_mem _)

private theorem forest_arc (h : Layout p) {a b} : (forest p).Adj a b ↔
    Edge (draw p) a b ∨ ∃ i, a = p.1 i ∧ b = root (tree p (some i)) := by
  change (_ ∨ _) ↔ _
  rw [edge_ordinary h]

private theorem forest_to_anchor (h : Layout p) (a i) : ¬ (forest p).Adj a (p.1 i) := by
  rintro (⟨j, ar⟩ | ⟨l, -, e⟩)
  · apply h.nonanchor j i
    rw [vertices_eq_targets]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := Prod.snd) ar)
  · exact start_ne h i _ e

private theorem forest_from_anchor (h : Layout p) {i v} : (forest p).Adj (p.1 i) v ↔
    v = root (tree p (some i)) := by
  rw [forest_arc h]
  simp only [Edge, draw_anchor h, View.Has, false_or, h.anchors.eq_iff, exists_eq_left']

private theorem forest_to_root (h : Layout p) (a) : ¬ (forest p).Adj a (root (tree p none)) := by
  intro e
  rcases (forest_arc h).1 e with o | ⟨i,-,eq⟩
  · exact no_root_target h o
  · cases start_inj h eq

private theorem forest_parent (h : Layout p) {v j} (mem : v ∈ vertices (tree p j))
    (ne : v ≠ root (tree p none)) : ∃! a, (forest p).Adj a v := by
  by_cases atRoot : v = root (tree p j)
  · subst v
    cases j with
    | none => exact (ne rfl).elim
    | some i =>
      refine ⟨p.1 i, (forest_from_anchor h).mpr rfl, ?_⟩
      intro a ea
      rcases (forest_arc h).mp ea with e | ⟨l,al,il⟩
      · exact (no_root_target h e).elim
      · have eq := Option.some.inj (start_inj h il)
        exact al.trans (congrArg p.1 eq.symm)
  · obtain ⟨a, ea, unique⟩ := ordinary_parent h mem atRoot
    refine ⟨a, (forest_arc h).mpr (.inl ea), ?_⟩
    intro b eb
    rcases (forest_arc h).mp eb with e | ⟨l,-,vl⟩
    · exact unique b e
    · have jl : j = some l := h.disjoint mem (vl ▸ root_mem (tree p (some l)))
      subst j
      exact (atRoot vl).elim

private theorem forest_acyclic (h : Layout p) : (forest p).IsAcyclic := by
  let D : Digraph V := ⟨Edge (draw p)⟩
  have agree : forest p = restore D p.1 (fun i => root (tree p (some i))) := by
    ext u v
    exact forest_arc h
  rw [agree, restoredAcyclic]
  refine ⟨?_, ?_⟩
  · intro u cyc
    rcases h.covers u with ⟨i,rfl⟩ | ⟨j,mem⟩
    · obtain ⟨w,e,-⟩ := TransGen.head'_iff.mp cyc
      change (draw p (p.1 i)).Has w at e
      simp [draw_anchor h, View.Has] at e
    · exact no_cycle_of_fits _ (draw_fits h j) (h.nodup j) u mem cyc
  · intro i cyc
    obtain ⟨l, -, e⟩ := TransGen.tail'_iff.mp cyc
    exact h.nonanchor _ i ((mem_vertices (draw_fits h (some l))).mpr e)

private theorem forest_path_in_tree (h : Layout p) {a b j} (ha : a ∈ vertices (tree p j)) :
    ReflTransGen (forest p).Adj a b ↔ ReflTransGen (Edge (draw p)) a b := by
  constructor
  · intro path
    have aux : ReflTransGen (Edge (draw p)) a b ∧ b ∈ vertices (tree p j) := by
      induction path with
      | refl => exact ⟨.refl,ha⟩
      | tail _ e ih =>
        rcases (forest_arc h).mp e with ed | ⟨i,rfl,-⟩
        · exact ⟨ih.1.tail ed, (mem_vertices (draw_fits h j)).mpr
            (((mem_vertices (draw_fits h j)).mp ih.2).tail ed)⟩
        · exact (h.nonanchor j i ih.2).elim
    exact aux.1
  · exact ReflTransGen.mono (fun _ _ e => (forest_arc h).mpr (.inl e)) _ _

/-- Reachability from an anchor to a parent mark depends only on the component's core. -/
theorem anchor_reach_iff_occurs (h : Layout p) {i m} :
    ReflTransGen (forest p).Adj (p.1 i) (parent p m) ↔ (packedSignature (p.2 (some i))).occurs
      m := by
  rw [ReflTransGen.cases_head_iff, or_iff_right (nonanchor_parent h i m)]
  simp_rw [forest_from_anchor h]
  rw [← unpack_signature]
  change _ ↔ (tree p (some i)).signature.occurs m
  rw [occurs_iff (draw_fits h (some i))]
  simp_rw [mark_draw h]
  simpa using forest_path_in_tree h (b := parent p m) (root_mem (tree p (some i)))

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts Digraph.SecondNeighborhood

private theorem target_anchor (h : Layout p) {u i} : (reattach p).graph.Adj u (p.1 i) ↔
    ∃ s : Fin 2, parent p (i,s) = u := by
  constructor
  · rintro (e | ⟨⟨j,s⟩, rfl, eq⟩)
    · exact (forest_to_anchor h u i e).elim
    · exact ⟨s,h.anchors eq ▸ rfl⟩
  · rintro ⟨s,rfl⟩
    exact Or.inr ⟨(i,s), rfl, rfl⟩

private theorem target_ordinary (h : Layout p) {u v j} (mem : v ∈ vertices (tree p j)) :
    (reattach p).graph.Adj u v ↔ (forest p).Adj u v := by
  refine ⟨?_, Or.inl⟩
  rintro (e | ⟨m,-,rfl⟩)
  · exact e
  · exact (h.nonanchor j m.1 mem).elim

private theorem from_anchor (h : Layout p) {i v} :
    (reattach p).graph.Adj (p.1 i) v ↔ v = root (tree p (some i)) := by
  constructor
  · rintro (f | ⟨m, e, -⟩)
    · exact (forest_from_anchor h).mp f
    · exact (nonanchor_parent h i m e).elim
  · exact fun eq => Or.inl ((forest_from_anchor h).mpr eq)

private theorem from_ordinary (h : Layout p) {u v j} (mem : u ∈ vertices (tree p j)) :
    (reattach p).graph.Adj u v ↔ (draw p u).Has v ∨
      ∃ m : Fin k × Fin 2, MarkAt (draw p) m u ∧ v = p.1 m.1 := by
  change ((forest p).Adj u v ∨ ∃ m : Fin k × Fin 2, u = parent p m ∧ v = p.1 m.1) ↔ _
  rw [forest_arc h]
  simp_rw [mark_draw h]
  have absent : ¬ ∃ i, u = p.1 i ∧ v = root (tree p (some i)) := by
    rintro ⟨i,rfl,-⟩
    exact h.nonanchor _ _ mem
  rw [or_iff_left absent]
  grind [Edge]

private theorem anchor_degrees [Finite V] (h : Layout p) (i) :
    inDegree (reattach p).graph (p.1 i) = 2 ∧ outDegree (reattach p).graph (p.1 i) = 1 := by
  let A := (reattach p).graph
  have incoming : {u | A.Adj u (p.1 i)} = {parent p (i,0),parent p (i,1)} := by
    ext u
    simp only [Set.mem_ofPred_eq, A, target_anchor h, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, hs⟩
      fin_cases s <;> simp_all
    · rintro (rfl | rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  have ne : parent p (i,0) ≠ parent p (i,1) := by
    intro eq
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd (parent_inj h eq))
  have outgoing : outNeighborhood A (p.1 i) = {root (tree p (some i))} := by
    ext v
    exact from_anchor h
  change ({u | A.Adj u (p.1 i)} : Set V).ncard = 2 ∧ (outNeighborhood A (p.1 i)).ncard = 1
  rw [incoming, outgoing, Set.ncard_pair ne, Set.ncard_singleton]
  exact ⟨rfl,rfl⟩

private theorem ordinary_input [Finite V] (h : Layout p) {v j} (mem : v ∈ vertices (tree p j)) :
    inDegree (reattach p).graph v = if v = root (tree p none) then 0 else 1 := by
  split_ifs with hv
  · subst v
    have empty : {u | (reattach p).graph.Adj u (root (tree p none))} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun a e => forest_to_root h _ ((target_ordinary h mem).1 e)
    change ({u | (reattach p).graph.Adj u _} : Set V).ncard = 0
    rw [empty, Set.ncard_empty]
  · obtain ⟨a, ea, ua⟩ := forest_parent h mem hv
    have sing : {u | (reattach p).graph.Adj u v} = {a} := by
      ext u
      exact (target_ordinary h mem).trans ⟨ua u, fun eq => eq ▸ ea⟩
    change ({u | (reattach p).graph.Adj u v} : Set V).ncard = 1
    rw [sing, Set.ncard_singleton]

private theorem row_at (h : Layout p) {u j} (mem : u ∈ vertices (tree p j)) :
    (u,draw p u) ∈ records (tree p j) := by
  rw [← map_records] at mem
  obtain ⟨⟨v,w⟩, hw, eq⟩ := List.mem_map.mp mem
  subst u
  exact (draw_row h (show Row p v w from ⟨j,hw⟩)) ▸ hw

private def arity : View V M → ℕ
  | .leaf => 0
  | .unary _ _ | .fork _ _ => 2

private theorem ordinary_output (h : Layout p) {u j} (mem : u ∈ vertices (tree p j)) :
    outDegree (reattach p).graph u = arity (draw p u) := by
  let N := outNeighborhood (reattach p).graph u
  have edge (v) : v ∈ N ↔ _ := from_ordinary (v := v) h mem
  change N.ncard = _
  cases e : draw p u with
  | leaf =>
    have no : N = ∅ := by ext x; simp [edge, e, View.Has, MarkAt]
    rw [no, Set.ncard_empty]; rfl
  | unary m a =>
    have eq : N = {a, p.1 m.1} := by ext x; simp [edge, e, View.Has, MarkAt]
    have ed : Edge (draw p) u a := by simp [Edge, e, View.Has]
    obtain ⟨l, ha⟩ := ordinary_target h ed
    have ne : a ≠ p.1 m.1 := fun ex => h.nonanchor l m.1 (ex ▸ ha)
    rw [eq, Set.ncard_pair ne]; rfl
  | fork a b =>
    have eq : N = {a,b} := by ext x; simp [edge, e, View.Has, MarkAt]
    have lt := h.ordered (show (u,View.fork a b) ∈ records (tree p j) from e ▸ row_at h mem)
    rw [eq, Set.ncard_pair lt.ne]; rfl

/-- All index cycles are tested on the reduced component signatures. -/
def CoreDAG (p : Payload V k) : Prop :=
  ∀ i, ¬ TransGen (fun a b : Fin k × Fin 2 => (packedSignature (p.2 (some a.1))).occurs b) i i

/-- An ordinary network has a non-leaf root. -/
def RootLive (p : Payload V k) : Prop := draw p (root (tree p none)) ≠ .leaf

/-- A properly labelled layout with an acyclic core, regardless of shortcuts, restores to
an acyclic tree-child candidate. -/
theorem candidate [Finite V] (h : Layout p) (live : RootLive p) (dag : CoreDAG p) :
    (reattach p).Candidate := by
  classical
  let R := reattach p
  have ordinaryDeg {v j} (mem : v ∈ vertices (tree p j)) :
      outDegree R.graph v = 0 ∨ outDegree R.graph v = 2 := by
    rw [ordinary_output h mem]; cases draw p v <;> simp [arity]
  have dr : R.Degrees := by
    constructor
    · change inDegree (reattach p).graph (root (tree p none)) = 0
      simp only [ordinary_input h (root_mem (tree p none)), ite_true]
    · rw [show outDegree R.graph R.root = arity (draw p (root (tree p none))) from
      ordinary_output h (root_mem _)]
      cases e : draw p (root (tree p none)) with
      | leaf => exact (live e).elim
      | unary | fork => rfl
    · intro v hv
      rcases h.covers v with ⟨i,rfl⟩ | ⟨j,mem⟩
      · exact .inr (anchor_degrees h i)
      · change v ≠ root (tree p none) at hv
        exact .inl ⟨by rw [ordinary_input h mem, ite_eq_right hv], ordinaryDeg mem⟩
  refine ⟨h.anchors, fun i s t eq => congrArg Prod.snd (parent_inj h eq), forest_to_anchor h,
    ?_, dr, ?_, forest_acyclic h, ?_⟩
  · intro v
    constructor
    · intro hr
      rcases h.covers v with hi | ⟨j, mem⟩
      · exact hi
      · change inDegree (reattach p).graph v = 2 at hr
        rw [ordinary_input h mem] at hr
        split_ifs at hr
        contradiction
    · rintro ⟨i,rfl⟩
      exact (anchor_degrees h i).1
  · intro u hu
    rcases h.covers u with ⟨i,rfl⟩ | ⟨j,mem⟩
    · exact ⟨_, (forest_from_anchor h).2 rfl⟩
    · cases e : draw p u with
      | leaf => exact (hu ((ordinary_output h mem).trans (e ▸ rfl))).elim
      | unary m a => exact ⟨a, (forest_arc h).2 (.inl (by simp [Edge, e, View.Has]))⟩
      | fork a b => exact ⟨a, (forest_arc h).2 (.inl (by simp [Edge, e, View.Has]))⟩
  · intro i cycle
    apply dag i
    exact TransGen.mono (fun a b e => (anchor_reach_iff_occurs h (i := a.1) (m := b)).mp e) _ _
      cycle

private theorem view_ext {v w : View V M} (edges : ∀ x, v.Has x ↔ w.Has x)
    (tags : ∀ m, (∃ x, v = .unary m x) ↔ ∃ x, w = .unary m x)
    (ord₁ : ∀ a b, v = .fork a b → a < b) (ord₂ : ∀ a b, w = .fork a b → a < b) : v = w := by
  cases v with
  | leaf =>
    cases w with
    | leaf => rfl
    | unary m b => exact ((edges b).mpr rfl).elim
    | fork l r => exact ((edges l).mpr (Or.inl rfl)).elim
  | unary m a =>
    obtain ⟨w', hw'⟩ := (tags m).mp ⟨a,rfl⟩
    subst w
    rw [(edges a).mp rfl]
  | fork l r =>
    cases w with
    | leaf => exact ((edges l).mp (Or.inl rfl)).elim
    | unary m b =>
      obtain ⟨_,bad⟩ := (tags m).mpr ⟨b,rfl⟩
      contradiction
    | fork a b =>
      have hl := (edges l).mp (Or.inl rfl)
      have hr := (edges r).mp (Or.inr rfl)
      have e₁ := ord₁ l r rfl
      have e₂ := ord₂ a b rfl
      simp only [View.Has] at hl hr
      grind

private theorem draw_sorted (h : Layout p) {u a b} (e : draw p u = .fork a b) : a < b := by
  rcases h.covers u with ⟨i,rfl⟩ | ⟨j,mem⟩
  · rw [draw_anchor h] at e
    contradiction
  · exact h.ordered (e ▸ row_at h mem)

private theorem extracted_sorted [Finite V] {c : Code V k} (g : c.Candidate) {u a b}
    (e : ordinaryView g u = .fork a b) : a < b := by
  have spec := view_spec g u
  unfold ordinaryView at e
  split at e <;> try contradiction
  rename_i l r eq
  cases e
  rw [eq] at spec
  exact spec.2.1

private theorem draw_reattach [Finite V] (h : Layout p) (g : (reattach p).Candidate) :
    ordinaryView g = draw p := by
  funext u
  apply view_ext
  · intro v
    change Edge (ordinaryView g) u v ↔ Edge (draw p) u v
    rw [ordinaryEdge_iff g, g.two]
    change (forest p).Adj u v ∧ ¬ (∃ i, p.1 i = u) ↔ _
    rcases h.covers u with ⟨i,rfl⟩ | ⟨j,mem⟩
    · simp [Edge, draw_anchor h, View.Has, show ∃ l, p.1 l = p.1 i from ⟨i,rfl⟩]
    · have no (i) : u ≠ p.1 i := fun eq => h.nonanchor j i (eq ▸ mem)
      simp only [forest_arc h]
      grind
  · intro m
    exact (markAt_iff g (m := m) (v := u)).trans (mark_draw h).symm
  · exact fun _ _ => extracted_sorted g
  · exact fun _ _ => draw_sorted h

/-- Reattach any independently labelled, ordered payload that passes the candidate checks;
extracting again returns exactly the original cores, chains, tree slots and vertex labels. -/
theorem extract_reattach [Finite V] (h : Layout p) (g : (reattach p).Candidate) :
    extract ⟨reattach p, g⟩ = p := by
  apply Prod.ext
  · rfl
  · funext j
    have equalStart : start g j = root (tree p j) := by
      cases j with
      | none => rfl
      | some i => exact (forest_from_anchor h).mp ((anchorChild_iff g (i := i)).mpr rfl)
    have fit := (component_spec g j).2
    rw [draw_reattach h g] at fit
    have eq := eq_of_fits fit (draw_fits h j) ((component_spec g j).1.trans equalStart)
    exact pruneEquiv.symm.injective eq

/-- Purely core-based no-shortcut condition on the payload. -/
def Separated (p : Payload V k) : Prop :=
  ∀ i s t, s ≠ t → ¬ coreBetween (fun j => packedSignature (p.2 j)) (i,s) (i,t)

/-- Every locally well-labelled decoration of an acyclic, separated core (and non-leaf root)
reattaches to a feasible normal forest, irrespective of the specific trees on its paths. -/
theorem feasible [Finite V] (h : Layout p) (live : RootLive p) (dag : CoreDAG p)
    (sep : Separated p) : (reattach p).Feasible := by
  have g := candidate h live dag
  apply (feasible_iff_core g).2
  have eq : component g = p.2 := congrArg Prod.snd (extract_reattach h g)
  rw [eq]
  exact sep

/-- Whole-payload validity, with the global cycle and shortcut tests on the core only. -/
structure Admissible (p : Payload V k) : Prop where
  /-- Label distribution, parent names and canonical order are correct. -/
  layout : Layout p
  /-- The network root has children. -/
  live : RootLive p
  /-- The component attachments do not make a cycle. -/
  dag : CoreDAG p
  /-- The component attachments do not make a shortcut. -/
  separated : Separated p

/-- Extraction uses the original labels and records no repeated mark or fork orientation. -/
theorem layout_extract [Finite V] {c : Code V k} (h : c.Candidate) :
    Layout (extract ⟨c,h⟩) := by
  refine ⟨h.retInj, component_nodup h, ?_, ?_, ?_, ?_, ?_⟩
  · intro j i mem
    exact ordinary_of_mem h mem (h.two.mpr ⟨i,rfl⟩)
  · intro v j l mj ml
    exact (unique_component h (ordinary_of_mem h mj)).unique mj ml
  · intro v
    by_cases hv : IsReticulation c.graph v
    · exact .inl (h.two.mp hv)
    · exact .inr (unique_component h hv).exists
  · intro m
    exact ⟨_, (parentAt_extract h (m := m)).mpr rfl, fun _ hv =>
      ((parentAt_extract h).mp hv).symm⟩
  · intro j v a b recd
    exact extracted_sorted h (record_spec _ (component_spec h j).2 recd)

/-- The root of an extracted layout has an ordinary child. -/
theorem live_extract [Finite V] {c : Code V k} (h : c.Candidate) :
    RootLive (extract ⟨c,h⟩) := by
  let p := extract (⟨c,h⟩ : {c : Code V k // c.Candidate})
  have layout := layout_extract h
  have fit := draw_fits layout none
  have hs : root (tree p none) = c.root := (component_spec h none).1
  have em : c.root ∈ vertices (tree p none) := hs ▸ root_mem _
  obtain ⟨w, hw⟩ := h.ordinaryChild c.root (by rw [h.degrees.rootOut]; decide)
  have ordRoot : ¬ IsReticulation c.graph c.root := fun e => by
    change inDegree c.graph c.root = 2 at e
    rw [h.degrees.rootIn] at e
    contradiction
  have arc : (c.root,w) ∈ arcs (tree p none) :=
    (mem_arcs (component_spec h none).2).mpr ⟨em,(ordinaryEdge_iff h).mpr ⟨hw,ordRoot⟩⟩
  have ed := ((mem_arcs fit).mp arc).2
  intro leaf
  change draw p (root (tree p none)) = .leaf at leaf
  rw [hs] at leaf
  change (draw p c.root).Has w at ed
  simp only [leaf, View.Has] at ed

/-- Network presentations are in bijection with independently admissible decorated cores. -/
noncomputable def decorationEquiv [Finite V] : {c : Code V k // c.Feasible} ≃
    {p : Payload V k // Admissible p} where
  toFun x :=
    ⟨extract ⟨x.1,x.2.toCandidate⟩, layout_extract x.2.toCandidate, live_extract x.2.toCandidate,
      acyclic_component_indices x.2.toCandidate, (feasible_iff_core x.2.toCandidate).mp x.2⟩
  invFun p := ⟨reattach p.1, feasible p.2.layout p.2.live p.2.dag p.2.separated⟩
  left_inv x := Subtype.ext (reattach_extract x.2.toCandidate)
  right_inv p := Subtype.ext (extract_reattach p.2.layout _)

/-- The formal power-series count can thus be computed on decorated cores instead of digraphs. -/
theorem card_decorated (k n : ℕ) :
    Nat.card {p : Payload (Fin n) k // Admissible p} =
      vertexLabelledNormalCount k n * (k.factorial * 2 ^ k) :=
  (Nat.card_congr decorationEquiv.symm).trans (card_feasible k n)

/-- When there is a reticulation, acyclicity of the core forces a parent mark in the root
component. The non-leaf-root side condition is then automatic for every decoration. -/
theorem live_of_positive (h : Layout p) (hk : 0 < k) (dag : CoreDAG p) : RootLive p := by
  classical
  intro leaf
  let D : Digraph (Fin k × Fin 2) :=
    ⟨fun a b => (packedSignature (p.2 (some a.1))).occurs b⟩
  have ac : D.IsAcyclic := dag
  have inhabitedMark : Nonempty (Fin k × Fin 2) := ⟨⟨⟨0,hk⟩,0⟩⟩
  obtain ⟨m, hm⟩ := ac.roots_nonempty
  obtain ⟨j,w,record⟩ := parent_present h m
  have sig : (packedSignature (p.2 j)).occurs m := by
    rw [← unpack_signature]
    apply (occurs_iff (draw_fits h j)).mpr
    exact ⟨_, (mem_vertices (draw_fits h j)).mp (mem_of_row record), (mark_draw h).mpr rfl⟩
  cases j with
  | some i => exact (Digraph.mem_roots.mp hm) (i,0) sig
  | none =>
    have fit := draw_fits h none
    change draw p (root (tree p none)) = .leaf at leaf
    generalize he : tree p none = t at fit leaf record
    cases t with
    | leaf v => simp [records] at record
    | mark v i t => cases leaf.symm.trans fit.1
    | fork v l r => cases leaf.symm.trans fit.1

/-- For positive reticulation counts, the only tests besides the labelled layout are finite
cycle and shortcut tests on the cores, with no tests on attached trees or chain lengths. -/
theorem admissible_iff_of_pos (hk : 0 < k) : Admissible p ↔ Layout p ∧ CoreDAG p ∧ Separated p :=
  ⟨fun ok => ⟨ok.layout, ok.dag, ok.separated⟩,
    fun ⟨hl, hd, hs⟩ => ⟨hl, live_of_positive hl hk hd, hd, hs⟩⟩

end NormalLayout

end Domains.Biology.Phylogenetics.FewReticulation
