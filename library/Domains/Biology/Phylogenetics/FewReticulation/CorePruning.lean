/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Nodup
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Relation
public import Mathlib.Tactic

/-!
# Pruning marked unary-binary trees

All vertex labels are retained in the path and tree decorations. Pruning and reinflation are
inverse, even for components with no marks.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulation

namespace NormalPruning

/-- A full binary offshoot, including its vertex labels. -/
inductive Plain (V : Type*) where
  /-- Terminal vertex. -/
  | leaf (v : V)
  /-- An unmarked branch with two ordered children. -/
  | fork (v : V) (l r : Plain V)

/-- A component after deleting its reticulation anchor. Unary vertices carry parent marks. -/
inductive Tree (V M : Type*) where
  /-- Terminal vertex. -/
  | leaf (v : V)
  /-- A marked parent with its remaining ordinary child. -/
  | mark (v : V) (i : M) (child : Tree V M)
  /-- An ordinary fork. -/
  | fork (v : V) (l r : Tree V M)

/-- The nonempty core: only marks and forks with marks on both sides remain. -/
inductive Core (M : Type*) where
  /-- Terminal mark. -/
  | tip (i : M)
  /-- A mark with more marks below it. -/
  | mark (i : M) (child : Core M)
  /-- An essential fork. -/
  | fork (l r : Core M)

/-- One omitted branch, including the side of the path on which the offshoot attaches. -/
abbrev Step (V : Type*) := V × Bool × Plain V

/-- Decoration below a leading chain. -/
def Body (V : Type*) {M : Type*} : Core M → Type _
  | .tip _ => V × Plain V
  | .mark _ c => V × (List (Step V) × Body V c)
  | .fork l r => V × (List (Step V) × Body V l) × (List (Step V) × Body V r)

/-- Decoration of one core, including the possibly empty chain above its first vertex. -/
abbrev Decor (V : Type*) {M : Type*} (c : Core M) := List (Step V) × Body V c

/-- A component either contains no marks, or specifies a nonempty core and its decoration. -/
abbrev Packed (V M : Type*) := Plain V ⊕ Σ c : Core M, Decor V c

variable {V M : Type*}

/-- Unique pruning algorithm on ordered component presentations. -/
def pack : Tree V M → Packed V M
  | .leaf v => .inl (.leaf v)
  | .mark v i t => match pack t with
    | .inl p => .inr ⟨.tip i, [], v, p⟩
    | .inr ⟨c, d⟩ => .inr ⟨.mark i c, [], v, d⟩
  | .fork v l r => match pack l, pack r with
    | .inl a, .inl b => .inl (.fork v a b)
    | .inl a, .inr ⟨c, path, d⟩ => .inr ⟨c, (v, false, a) :: path, d⟩
    | .inr ⟨c, path, d⟩, .inl a => .inr ⟨c, (v, true, a) :: path, d⟩
    | .inr ⟨c, d⟩, .inr ⟨c', d'⟩ => .inr ⟨.fork c c', [], v, d, d'⟩

/-- Regard a full binary tree as a tree admitting mark vertices. -/
def Plain.expand : Plain V → Tree V M
  | .leaf v => .leaf v
  | .fork v l r => .fork v l.expand r.expand

/-- Reattach side subtrees in order down a chain. -/
def chain : List (Step V) → Tree V M → Tree V M
  | [], t => t
  | (v, false, p) :: s, t => .fork v p.expand (chain s t)
  | (v, true, p) :: s, t => .fork v (chain s t) p.expand

/-- Reinflate the core and all its attached subtrees. -/
def inflate : (c : Core M) → Decor V c → Tree V M
  | .tip i, (s, v, p) => chain s (.mark v i p.expand)
  | .mark i c, (s, v, d) => chain s (.mark v i (inflate c d))
  | .fork l r, (s, v, dl, dr) => chain s (.fork v (inflate l dl) (inflate r dr))

/-- Inverse to pruning, including the case of a completely unmarked component. -/
def unpack : Packed V M → Tree V M
  | .inl p => p.expand
  | .inr ⟨c, d⟩ => inflate c d

private theorem inflate_step (c : Core M) (v : V) (side : Bool) (p : Plain V) (s : List (Step V))
    (d : Body V c) : inflate c ((v, side, p) :: s, d) = if side then
      .fork v (inflate c (s, d)) p.expand else .fork v p.expand (inflate c (s, d)) := by
  cases c <;> cases side <;> rfl

/-- Reattaching the cut branches recovers every original labelled vertex and mark. -/
theorem unpack_pack (t : Tree V M) : unpack (pack t) = t := by
  induction t with
  | leaf _ => rfl
  | mark v i t ih =>
    rw [pack]
    generalize pack t = p at ih ⊢
    rcases p with p | ⟨c, d⟩ <;> exact congrArg (Tree.mark v i) ih
  | fork v l r hl hr =>
    rw [pack]
    generalize pack l = a at hl ⊢
    generalize pack r = b at hr ⊢
    rcases a with a | ⟨c, s, d⟩ <;> rcases b with b | ⟨c', s', d'⟩
    · exact congrArg₂ (Tree.fork v) hl hr
    · simpa only [unpack, inflate_step, Bool.false_eq_true, ite_false] using
        congrArg₂ (Tree.fork v) hl hr
    · simpa only [unpack, inflate_step, ite_true] using congrArg₂ (Tree.fork v) hl hr
    · exact congrArg₂ (Tree.fork v) hl hr

/-- Pruning an unmarked tree returns that same free tree. -/
theorem pack_plain (p : Plain V) : pack (p.expand : Tree V M) = .inl p := by
  induction p with
  | leaf _ => rfl
  | fork _ _ _ hl hr => simp only [Plain.expand, pack, hl, hr]

private theorem pack_chain (s : List (Step V)) {t : Tree V M} {c : Core M} {d : Body V c}
    (h : pack t = .inr ⟨c, [], d⟩) : pack (chain s t) = .inr ⟨c, s, d⟩ := by
  induction s with
  | nil => exact h
  | cons st s ih =>
    rcases st with ⟨v, side, p⟩
    cases side <;> simp only [chain, pack, pack_plain, ih]

/-- Inflation followed by pruning recovers the prescribed decoration. -/
theorem pack_inflate (c : Core M) (d : Decor V c) : pack (inflate c d) = .inr ⟨c, d⟩ := by
  induction c with
  | tip i =>
    rcases d with ⟨s, v, p⟩
    exact pack_chain s (by simp only [pack, pack_plain])
  | mark i c ih =>
    rcases d with ⟨s, v, child⟩
    exact pack_chain s (by simp only [pack, ih])
  | fork l r hl hr =>
    rcases d with ⟨s, v, left, right⟩
    exact pack_chain s (by simp only [pack, hl, hr])

/-- Pruning is a bijection, without quotienting, on plane vertex-labelled presentations. -/
def pruneEquiv : Tree V M ≃ Packed V M where
  toFun := pack
  invFun := unpack
  left_inv := unpack_pack
  right_inv
    | .inl p => pack_plain p
    | .inr ⟨c, d⟩ => pack_inflate c d

/-- A component signature records mark occurrence and strict mark ancestry. -/
structure Signature (M : Type*) where
  /-- Marks present anywhere in the component. -/
  occurs : M → Prop
  /-- Ordered pairs related by strict descent. -/
  before : M → M → Prop

/-- No parent marks or ancestry pairs. -/
def emptySig : Signature M := ⟨fun _ => False, fun _ _ => False⟩

/-- A unary parent mark precedes every mark in its child subtree. -/
def unarySig (i : M) (s : Signature M) : Signature M :=
  ⟨fun j => j = i ∨ s.occurs j, fun a b => (a = i ∧ s.occurs b) ∨ s.before a b⟩

/-- At a fork only pairs in the same branch are comparable. -/
def forkSig (s t : Signature M) : Signature M :=
  ⟨fun i => s.occurs i ∨ t.occurs i, fun i j => s.before i j ∨ t.before i j⟩

/-- Mark occurrence and strict ancestry before pruning. -/
def Tree.signature : Tree V M → Signature M
  | .leaf _ => emptySig
  | .mark _ i t => unarySig i t.signature
  | .fork _ l r => forkSig l.signature r.signature

/-- Mark occurrence and strict ancestry in the retained core. -/
def Core.signature : Core M → Signature M
  | .tip i => unarySig i emptySig
  | .mark i t => unarySig i t.signature
  | .fork l r => forkSig l.signature r.signature

private theorem fork_empty (s : Signature M) :
    forkSig emptySig s = s ∧ forkSig s emptySig = s := by
  cases s with
  | mk occ bef => simp [emptySig, forkSig]

private theorem plain_sig (p : Plain V) : (p.expand : Tree V M).signature = emptySig := by
  induction p with
  | leaf _ => rfl
  | fork _ _ _ hl hr => rw [Plain.expand, Tree.signature, hl, hr, (fork_empty _).1]

private theorem chain_sig (s : List (Step V)) (t : Tree V M) : (chain s t).signature =
  t.signature := by
  induction s with
  | nil => rfl
  | cons st s ih =>
    rcases st with ⟨v, side, p⟩
    cases side <;> simp only [chain, Tree.signature, plain_sig, ih, (fork_empty _).1,
      (fork_empty _).2]

/-- Inflating any decoration preserves *exactly* the strict ancestry and occurrence of marks. -/
theorem inflate_signature (c : Core M) (d : Decor V c) :
    (inflate c d).signature = c.signature := by
  induction c with
  | tip i => rcases d with ⟨s, v, p⟩; simp only [inflate, chain_sig, Tree.signature, plain_sig,
      Core.signature]
  | mark i c ih => rcases d with ⟨s, v, p⟩; simp only [inflate, chain_sig, Tree.signature, ih,
      Core.signature]
  | fork l r hl hr => rcases d with ⟨s, v, dl, dr⟩; simp only [inflate, chain_sig, Tree.signature,
      hl, hr, Core.signature]

/-- The component signature read solely from its reduced core, without any decorations. -/
def packedSignature : Packed V M → Signature M
  | .inl _ => emptySig
  | .inr ⟨c, _⟩ => c.signature

/-- Free offshoot trees and suppressed chains do not participate in the signature. -/
theorem unpack_signature (p : Packed V M) : (unpack p).signature = packedSignature p := by
  rcases p with t | ⟨c, d⟩
  · exact plain_sig t
  · exact inflate_signature c d

end NormalPruning

namespace NormalDrawing
open NormalPruning Relation

/-- Adjacency table at one vertex, with an ordering of binary children. -/
inductive View (V M : Type*) where
  /-- No outgoing forest edge. -/
  | leaf
  /-- Single child, with a mark on this unary vertex. -/
  | unary (m : M) (child : V)
  /-- Two ordered children. -/
  | fork (l r : V)

variable {V M : Type*}

/-- Set of children described by a local view. -/
def View.Has : View V M → V → Prop
  | .leaf, _ => False
  | .unary _ w, x => x = w
  | .fork l r, x => x = l ∨ x = r

/-- Edges encoded by one local view per vertex. -/
def Edge (d : V → View V M) (u v : V) := (d u).Has v

/-- Label at the root of a syntax tree. -/
def root : Tree V M → V
  | .leaf v | .mark v _ _ | .fork v _ _ => v

/-- Preorder enumeration, including the internal vertex labels. -/
def vertices : Tree V M → List V
  | .leaf v => [v]
  | .mark v _ t => v :: vertices t
  | .fork v l r => v :: (vertices l ++ vertices r)

/-- The entire syntax tree agrees vertex by vertex with the ordered adjacency table. -/
def Fits (d : V → View V M) : Tree V M → Prop
  | .leaf v => d v = .leaf
  | .mark v m t => d v = .unary m (root t) ∧ Fits d t
  | .fork v l r => d v = .fork (root l) (root r) ∧ Fits d l ∧ Fits d r

/-- Well-founded expansion builds a tree at every vertex. -/
theorem exists_tree (d : V → View V M) (wf : WellFounded (fun x y => Edge d y x)) (v : V) :
    ∃ t, root t = v ∧ Fits d t := by
  induction v using wf.induction with
  | h v ih =>
    cases eq : d v with
    | leaf => exact ⟨.leaf v, rfl, eq⟩
    | unary m c =>
      obtain ⟨t, ht, fit⟩ := ih c (by simp [Edge, eq, View.Has])
      exact ⟨.mark v m t, rfl, ht.symm ▸ eq, fit⟩
    | fork a b =>
      obtain ⟨l, hl, fitl⟩ := ih a (by simp [Edge, eq, View.Has])
      obtain ⟨r, hr, fitr⟩ := ih b (by simp [Edge, eq, View.Has])
      exact ⟨.fork v l r, rfl, hl.symm ▸ hr.symm ▸ eq, fitl, fitr⟩

/-- The ordered view and the root label determine the tree, including its marks. -/
theorem eq_of_fits {d : V → View V M} {t u : Tree V M}
    (h : Fits d t) (g : Fits d u) (e : root t = root u) : t = u := by
  induction t generalizing u <;> cases u <;> simp only [Fits] at h g <;>
    simp only [root] at e <;> grind

/-- Build the uniquely specified tree below a forest vertex. -/
noncomputable def treeAt (d : V → View V M) (wf : WellFounded (fun x y => Edge d y x))
    (v : V) : Tree V M := Classical.choose (exists_tree d wf v)

/-- The constructed tree has exactly the indicated root and child views. -/
theorem treeAt_spec (d : V → View V M) (wf : WellFounded (fun x y => Edge d y x)) (v : V) :
    root (treeAt d wf v) = v ∧ Fits d (treeAt d wf v) := Classical.choose_spec (exists_tree d wf v)

/-- Occurring labels are precisely the vertices reachable in the actual drawing. -/
theorem mem_vertices {d : V → View V M} {t : Tree V M} (h : Fits d t) {x : V} :
    x ∈ vertices t ↔ ReflTransGen (Edge d) (root t) x := by
  induction t with
  | leaf v =>
    change d v = .leaf at h
    rw [ReflTransGen.cases_head_iff]
    simp [vertices, root, Edge, h, View.Has, eq_comm]
  | mark v m t ih =>
    rw [ReflTransGen.cases_head_iff]
    change x ∈ v :: vertices t ↔ v = x ∨ ∃ w, Edge d v w ∧ _
    simp only [List.mem_cons, ih h.2, Edge, h.1, View.Has]
    grind
  | fork v l r hl hr =>
    rw [ReflTransGen.cases_head_iff]
    change x ∈ v :: (vertices l ++ vertices r) ↔ v = x ∨ ∃ w, Edge d v w ∧ _
    simp only [List.mem_cons, List.mem_append, hl h.2.1, hr h.2.2, Edge, h.1, View.Has]
    grind

private theorem compare_ancestors {R : V → V → Prop}
    (unique : ∀ {u w v}, R u v → R w v → u = w) {a b v : V}
    (h : ReflTransGen R a v) (g : ReflTransGen R b v) :
    ReflTransGen R a b ∨ ReflTransGen R b a := by
  induction h with
  | refl => exact .inr g
  | @tail u v haut eu ih =>
    rcases reflTransGen_iff_eq_or_transGen.mp g with eq | path
    · exact .inl (eq ▸ haut.tail eu)
    · obtain ⟨w, hbw, ew⟩ := TransGen.tail'_iff.mp path
      exact ih (unique ew eu ▸ hbw)

/-- Distinct child branches in an acyclic graph with at most one parent cannot meet. -/
theorem disjoint_descendants {R : V → V → Prop} (noLoop : ∀ u, ¬ TransGen R u u)
    (unique : ∀ {u w v}, R u v → R w v → u = w) {u a b x : V}
    (left : R u a) (right : R u b) (ab : a ≠ b) (ha : ReflTransGen R a x)
    (hb : ReflTransGen R b x) : False := by
  have bad {a b : V} (ea : R u a) (eb : R u b) (ne : a ≠ b) (path : ReflTransGen R a b) :
      False := by
    rcases reflTransGen_iff_eq_or_transGen.mp path with eq | strict
    · exact ne eq.symm
    · obtain ⟨w, haw, ew⟩ := TransGen.tail'_iff.mp strict
      exact noLoop u ((TransGen.single ea).trans_left (unique ew eb ▸ haw))
  rcases compare_ancestors (R := R) unique ha hb with hab | hba
  · exact bad left right ab hab
  · exact bad right left ab.symm hba

/-- In a forest the traversal visits every vertex label at most once. -/
theorem nodup_vertices {d : V → View V M} (noLoop : ∀ u, ¬ TransGen (Edge d) u u)
    (unique : ∀ {u w v}, Edge d u v → Edge d w v → u = w)
    (distinct : ∀ {v a b}, d v = .fork a b → a ≠ b) {t : Tree V M} (h : Fits d t) :
    (vertices t).Nodup := by
  have not_back {v : V} {t : Tree V M} (e : Edge d v (root t)) (fit : Fits d t) :
      v ∉ vertices t := fun hv => noLoop _ ((TransGen.single e).trans_left ((mem_vertices
        fit).1 hv))
  induction t with
  | leaf => simp [vertices]
  | mark v m t ih =>
    exact List.nodup_cons.mpr ⟨not_back (by simp [Edge, h.1, View.Has]) h.2, ih h.2⟩
  | fork v l r hl hr =>
    have el : Edge d v (root l) := by simp [Edge, h.1, View.Has]
    have er : Edge d v (root r) := by simp [Edge, h.1, View.Has]
    rw [vertices, List.nodup_cons, List.nodup_append]
    refine ⟨fun hv => (List.mem_append.mp hv).elim (not_back el h.2.1) (not_back er h.2.2),
      hl h.2.1, hr h.2.2, ?_⟩
    intro x hxl y hyr eq
    subst y
    exact disjoint_descendants (R := Edge d) noLoop unique el er (distinct h.1)
      ((mem_vertices h.2.1).mp hxl) ((mem_vertices h.2.2).mp hyr)

/-- Labels and their immediate child views in a traversed tree. -/
def records : Tree V M → List (V × View V M)
  | .leaf v => [(v, .leaf)]
  | .mark v m t => (v, .unary m (root t)) :: records t
  | .fork v l r => (v, .fork (root l) (root r)) :: (records l ++ records r)

/-- Preorder is the first-coordinate projection of the adjacency records. -/
theorem map_records (t : Tree V M) : (records t).map Prod.fst = vertices t := by
  induction t <;> simp_all [records, vertices]

/-- Traversal preserves the entire local adjacency and marking information. -/
theorem record_spec {d : V → View V M} (t : Tree V M) (fit : Fits d t) {v : V} {w : View V M}
    (mem : (v, w) ∈ records t) : d v = w := by
  induction t with
  | leaf u =>
    have eq : (v,w) = (u,View.leaf) := List.mem_singleton.mp mem
    cases eq
    exact fit
  | mark u m t ih =>
    rcases List.mem_cons.mp mem with eq | child
    · cases eq
      exact fit.1
    · exact ih fit.2 child
  | fork u l r hl hr =>
    rcases List.mem_cons.mp mem with eq | sub
    · cases eq
      exact fit.1
    · exact (List.mem_append.mp sub).elim (hl fit.2.1) (hr fit.2.2)

/-- The drawing puts mark `m` at vertex `v`. -/
def MarkAt (d : V → View V M) (m : M) (v : V) := ∃ w, d v = .unary m w

private theorem occ_aux {d : V → View V M} {t : Tree V M} (fit : Fits d t) {m : M} :
    t.signature.occurs m ↔ ∃ x ∈ vertices t, MarkAt d m x := by
  induction t with
  | leaf v =>
    change False ↔ _
    simp [vertices, MarkAt, (show d v = .leaf from fit)]
  | mark u i t ih =>
    change m = i ∨ t.signature.occurs m ↔ _
    rw [ih fit.2]
    simp only [vertices, List.mem_cons]
    have atRoot : MarkAt d m u ↔ m = i := by simp [MarkAt, fit.1, eq_comm]
    grind
  | fork u l r hl hr =>
    change l.signature.occurs m ∨ r.signature.occurs m ↔ _
    rw [hl fit.2.1, hr fit.2.2]
    have notRoot : ¬ MarkAt d m u := by simp [MarkAt, fit.1]
    simp only [vertices, List.mem_cons, List.mem_append]
    grind

/-- Occurrence in the tree is exactly occurrence at a reachable node in the drawing. -/
theorem occurs_iff {d : V → View V M} {t : Tree V M} (fit : Fits d t) {m : M} :
    t.signature.occurs m ↔ ∃ x, ReflTransGen (Edge d) (root t) x ∧ MarkAt d m x := by
  simp_rw [occ_aux fit (m := m), mem_vertices fit]

/-- Strict mark ancestry in the tree is exactly positive-length reachability in the drawing. -/
theorem before_iff {d : V → View V M} {t : Tree V M} (fit : Fits d t) {i j : M} :
    t.signature.before i j ↔ ∃ x ∈ vertices t, MarkAt d i x ∧
      ∃ y, TransGen (Edge d) x y ∧ MarkAt d j y := by
  induction t with
  | leaf v =>
    change False ↔ _
    simp [vertices, MarkAt, (show d v = .leaf from fit)]
  | mark u m t ih =>
    change (i = m ∧ t.signature.occurs j) ∨ t.signature.before i j ↔ _
    rw [occurs_iff fit.2 (m := j), ih fit.2]
    have atRoot : MarkAt d i u ↔ i = m := by simp [MarkAt, fit.1, eq_comm]
    have strict y : TransGen (Edge d) u y ↔ ReflTransGen (Edge d) (root t) y := by
      rw [TransGen.head'_iff]
      simp [Edge, fit.1, View.Has]
    simp only [vertices, List.mem_cons]
    grind
  | fork u l r hl hr =>
    change l.signature.before i j ∨ r.signature.before i j ↔ _
    rw [hl fit.2.1, hr fit.2.2]
    have notRoot : ¬ MarkAt d i u := by simp [MarkAt, fit.1]
    simp only [vertices, List.mem_cons, List.mem_append]
    grind

/-- Parent and child labels, in preorder of the child. -/
def arcs : Tree V M → List (V × V)
  | .leaf _ => []
  | .mark v _ t => (v, root t) :: arcs t
  | .fork v l r => ((v, root l) :: arcs l) ++ ((v, root r) :: arcs r)

/-- Every vertex position other than the root has precisely one incoming arc position. -/
theorem vertices_eq_targets (t : Tree V M) : vertices t = root t :: (arcs t).map Prod.snd := by
  induction t with
  | leaf => rfl
  | mark _ _ _ ih => simp only [vertices, arcs, root, List.map_cons, ih]
  | fork _ _ _ hl hr => simp only [vertices, arcs, root, List.map_append, List.map_cons, hl, hr,
      List.cons_append]

/-- An arc belongs to the tree iff its parent occurs there and the local drawing gives the edge. -/
theorem mem_arcs {d : V → View V M} {t : Tree V M} (fit : Fits d t) {x y : V} :
    (x,y) ∈ arcs t ↔ x ∈ vertices t ∧ Edge d x y := by
  induction t with
  | leaf v =>
    simp only [arcs, List.not_mem_nil, vertices, List.mem_singleton, false_iff, not_and]
    rintro rfl
    simp only [Edge, (show d x = .leaf from fit), View.Has, not_false_eq_true]
  | mark v m t ih =>
    have atRoot : Edge d v y ↔ y = root t := by rw [Edge, fit.1, View.Has]
    simp only [arcs, vertices, List.mem_cons, Prod.mk.injEq, ih fit.2]
    grind
  | fork v l r hl hr =>
    have atRoot : Edge d v y ↔ y = root l ∨ y = root r := by rw [Edge, fit.1, View.Has]
    simp only [arcs, vertices, List.mem_append, List.mem_cons, Prod.mk.injEq, hl fit.2.1,
      hr fit.2.2]
    grind

/-- A tree with distinct labels has no directed cycle at any vertex. -/
theorem no_cycle_of_fits {d : V → View V M} (t : Tree V M) (fit : Fits d t)
    (nd : (vertices t).Nodup) (x : V) (mem : x ∈ vertices t) : ¬ TransGen (Edge d) x x := by
  induction t with
  | leaf v =>
    obtain rfl : x = v := List.mem_singleton.mp mem
    rintro path
    obtain ⟨w, e, -⟩ := TransGen.head'_iff.mp path
    simp [Edge, (show d x = .leaf from fit), View.Has] at e
  | mark v m t ih =>
    rcases List.mem_cons.mp mem with rfl | sub
    · rintro path
      obtain ⟨w, e, back⟩ := TransGen.head'_iff.mp path
      have eq : w = root t := by simpa only [Edge, fit.1, View.Has] using e
      exact (List.nodup_cons.mp nd).1 ((mem_vertices fit.2).mpr (eq ▸ back))
    · exact ih fit.2 (List.nodup_cons.mp nd).2 sub
  | fork v l r hl hr =>
    have both := List.nodup_append.mp (List.nodup_cons.mp nd).2
    rcases List.mem_cons.mp mem with rfl | sub
    · rintro path
      obtain ⟨w, e, back⟩ := TransGen.head'_iff.mp path
      have which : w = root l ∨ w = root r := by simpa only [Edge, fit.1, View.Has] using e
      apply (List.nodup_cons.mp nd).1
      apply List.mem_append.mpr
      rcases which with eq | eq
      · exact .inl ((mem_vertices fit.2.1).mpr (eq ▸ back))
      · exact .inr ((mem_vertices fit.2.2).mpr (eq ▸ back))
    · exact (List.mem_append.mp sub).elim (hl fit.2.1 both.1) (hr fit.2.2 both.2.1)

end NormalDrawing

end Domains.Biology.Phylogenetics.FewReticulation
