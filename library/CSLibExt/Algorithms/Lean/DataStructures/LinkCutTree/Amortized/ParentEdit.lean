/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.LinkCutTree
import Mathlib.Data.List.Pairwise

/-!
# Changes to represented parents

A legal link or cut in a valid rooted forest preserves the vertex set and changes only the
selected vertex’s parent.
-/

namespace Cslib.Algorithms.Lean.LinkCutTree.SplayForest.Analysis

/-- A represented rooted tree with stable natural-number handles. -/
public abbrev RT := EulerTourTree.Tree Nat

/-- Preorder records assigning every vertex its represented parent. -/
@[expose] public def labeled (u : Option Nat) : RT → List (Nat × Option Nat)
  | .node r cs => (r, u) :: cs.flatMap (labeled (some r))

/-- The represented parent table, with no parent at each component root. -/
@[expose] public def records (f : State Nat) := f.forest.flatMap (labeled none)

private theorem labels_vertices (t : RT) (u : Option Nat) : (labeled u t).map Prod.fst =
    t.vertices := by
  induction t using EulerTourTree.Tree.children_ind generalizing u with
  | node r cs ih =>
    rw [labeled, EulerTourTree.Tree.vertices_node, List.map_cons, List.map_flatMap]
    congr 1
    exact List.flatMap_congr (fun c hc => ih c hc _)

private theorem labeled_parent {t : RT} {u : Option Nat} {x y : Nat} :
    (y, some x) ∈ labeled u t ↔ (t.root = y ∧ u = some x) ∨ ParentChild x y t := by
  induction t using EulerTourTree.Tree.children_ind generalizing u with
  | node r cs ih =>
    simp only [labeled, List.mem_cons, List.mem_flatMap, parentChild_node, parentChildList_iff]
    have rootEq : (EulerTourTree.Tree.node r cs).root = r := rfl
    rw [rootEq]
    simp only [Prod.mk.injEq]
    grind

private theorem labeled_root {t : RT} {u : Option Nat} {y : Nat} :
    (y, none) ∈ labeled u t ↔ t.root = y ∧ u = none := by
  induction t using EulerTourTree.Tree.children_ind generalizing u with
  | node r cs ih => simp [labeled, eq_comm]; grind

/-- Projecting the parent table onto its handles lists each tree’s vertices in preorder. -/
public theorem record_keys (f : State Nat) : (records f).map Prod.fst =
    f.forest.flatMap EulerTourTree.Tree.vertices := by
  simp only [records, List.map_flatMap]; exact List.flatMap_congr (fun t _ =>
      labels_vertices t none)

/-- A table entry with a parent corresponds to a directed parent-child edge in the forest. -/
public theorem record_some {f : State Nat} {x y : Nat} : (y, some x) ∈ records f ↔
    ∃ t ∈ f.forest, ParentChild x y t := by simp [records, labeled_parent]

/-- A table entry without a parent corresponds to the root of a represented tree. -/
public theorem record_none {f : State Nat} {y : Nat} : (y, none) ∈ records f ↔
    ∃ t ∈ f.forest, t.root = y := by simp [records, labeled_root]

/-- A single change of represented parent preserving the allocated vertices. -/
public structure Delta (f g : State Nat) (v : Nat) (u : Option Nat) : Prop where
  /-- Editing an edge preserves vertex membership. -/
  names : ∀ {j}, g.Mem j ↔ f.Mem j
  /-- The edited vertex has the specified parent after the edit. -/
  changed : (v, u) ∈ records g
  /-- All other parent records in the resulting forest already existed. -/
  inherited : ∀ r ∈ records g, r.1 ≠ v → r ∈ records f

private theorem root_swap {t : RT} {v u q r} (different : r.1 ≠ v) (rootV : t.root = v) :
    r ∈ labeled u t ↔ r ∈ labeled q t := by
  cases t with
  | node k cs =>
    change k = v at rootV; subst k
    simp only [labeled, List.mem_cons]
    have hr (a : Option Nat) : r ≠ (v, a) := fun e => different (congrArg Prod.fst e)
    simp [hr]

private theorem find_in_list {cs : List RT} {x t} (f : findSubtree.findSubtreeList x cs = some t) :
    ∃ c ∈ cs, findSubtree x c = some t := by
  induction cs with
  | nil => simp [findSubtree.findSubtreeList] at f
  | cons c cs ih =>
    cases e : findSubtree x c with
    | none =>
      simp only [findSubtree.findSubtreeList, e] at f
      obtain ⟨d, hd, h⟩ := ih f
      exact ⟨d, List.mem_cons_of_mem _ hd, h⟩
    | some d =>
      simp only [findSubtree.findSubtreeList, e, Option.some.injEq] at f
      cases f
      exact ⟨c, List.mem_cons_self, e⟩

private theorem subtree_rows {x t sub} (f : findSubtree x t = some sub) (u : Option Nat) :
    ∃ q, labeled q sub ⊆ labeled u t := by
  induction t using EulerTourTree.Tree.children_ind generalizing u with
  | node k cs ih =>
    by_cases eq : k = x
    · subst k; simp only [findSubtree, ↓reduceIte, Option.some.injEq] at f; subst sub; exact ⟨u,
        fun _ h => h⟩
    · simp only [findSubtree, eq, ↓reduceIte] at f
      obtain ⟨c, hc, e⟩ := find_in_list f
      obtain ⟨q, h⟩ := ih c hc e (some k)
      rw [labeled]; exact ⟨q, fun j hj => List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc,
          h hj⟩)⟩

private theorem prune_child {x cs c} (hc : c ∈ pruneAt.pruneList x (cs : List RT)) :
    ∃ d ∈ cs, pruneAt x d = some c := by
  induction cs with
  | nil => simp [pruneAt.pruneList] at hc
  | cons d ds ih =>
    cases e : pruneAt x d with
    | none => simp only [pruneAt.pruneList, e] at hc; obtain ⟨a, ha, eq⟩ := ih hc; exact ⟨a,
        List.mem_cons_of_mem _ ha, eq⟩
    | some a =>
      simp only [pruneAt.pruneList, e, List.mem_cons] at hc
      rcases hc with rfl | h
      · exact ⟨d, List.mem_cons_self, e⟩
      · obtain ⟨a, ha, eq⟩ := ih h; exact ⟨a, List.mem_cons_of_mem _ ha, eq⟩

private theorem prune_subset {x t rem} (hp : pruneAt x (t : RT) = some rem) (u : Option Nat) :
    labeled u rem ⊆ labeled u t := by
  induction t using EulerTourTree.Tree.children_ind generalizing rem u with
  | node k cs ih =>
    by_cases eq : k = x
    · simp [pruneAt, eq] at hp
    · simp only [pruneAt, eq, ↓reduceIte, Option.some.injEq] at hp; subst rem
      intro j hj; simp only [labeled, List.mem_cons, List.mem_flatMap] at hj ⊢
      rcases hj with e | ⟨c, hc, jc⟩
      · exact .inl e
      · obtain ⟨d, hd, pr⟩ := prune_child hc
        exact .inr ⟨d, hd, ih d hd pr _ jc⟩

private theorem tree_disjoint {f : State Nat} (valid : f.Valid) {a b : RT} (ha : a ∈ f.forest)
    (hb : b ∈ f.forest) (ne : a ≠ b) : a.vertices.Disjoint b.vertices := by
  let R (c d : RT) := c.vertices.Disjoint d.vertices
  let symmR : Std.Symm R := ⟨fun _ _ z _ hq hp => z hp hq⟩
  have rel : f.forest.Pairwise R := (List.nodup_flatMap.mp valid.1).2
  exact rel.forall ha hb ne

/-- Cutting a non-root in a valid forest changes its represented parent to `none`. -/
public theorem cut_delta {f : State Nat} (v : f.Valid) {x : Nat} {t : RT} (ft : findTree x
    f.forest = some t)
    (nonroot : t.root ≠ x) : Delta f (f.cut x) x none := by
  obtain ⟨mem, xt⟩ := findTree_eq_some_spec ft
  obtain ⟨sub, hsub⟩ := findSubtree_eq_some_of_mem xt
  have rt := root_findSubtree hsub
  have existRem : ∃ rem, pruneAt x t = some rem := by
    cases t with
    | node k cs => exact ⟨.node k (pruneAt.pruneList x cs), by simp [pruneAt,
        show k ≠ x from nonroot]⟩
  obtain ⟨rem, pr⟩ := existRem
  have split := perm_vertices_pruneAt ((List.nodup_flatMap.mp v.1).1 t mem) hsub pr
  have forestEq := State.cut_forest_eq_some ft hsub pr
  have vertex := perm_flatMap_removeTree v.1 ft
  have dom {j : Nat} : (f.cut x).Mem j ↔ f.Mem j := by
    change (∃ d ∈ _, _) ↔ ∃ d ∈ _, _
    rw [← List.mem_flatMap, ← List.mem_flatMap, forestEq]
    simpa [List.flatMap_append] using ((split.symm.append_left ((removeTree x f.forest).flatMap
      EulerTourTree.Tree.vertices)).trans vertex).mem_iff (a := j)
  refine ⟨dom, record_none.mpr ⟨sub, by rw [forestEq]; simp, rt⟩, ?_⟩
  intro r hr ne
  obtain ⟨c, hc, cr⟩ := List.mem_flatMap.mp hr
  rw [forestEq] at hc
  rcases List.mem_append.mp hc with old | short
  · exact List.mem_flatMap.mpr ⟨c, (mem_removeTree.mp old).1, cr⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at short
    rcases short with rfl | rfl
    · exact List.mem_flatMap.mpr ⟨t, mem, prune_subset pr none cr⟩
    · obtain ⟨q, all⟩ := subtree_rows hsub none
      exact List.mem_flatMap.mpr ⟨t, mem, all ((root_swap ne rt).mp cr)⟩

private theorem graft_list_rows (y : Nat) (v : RT) {u : Option Nat} (cs : List RT)
    (ih : ∀ c ∈ cs, ∀ d, graftAt y v c = some d → ∀ tag,
      tag ∈ labeled u d ↔ tag ∈ labeled u c ∨ tag ∈ labeled (some y) v)
    {ds} (op : graftAt.graftAtList y v cs = some ds) {tag} :
    tag ∈ ds.flatMap (labeled u) ↔ tag ∈ cs.flatMap (labeled u) ∨ tag ∈ labeled (some y) v := by
  induction cs generalizing ds with
  | nil => simp [graftAt.graftAtList] at op
  | cons c cs rec =>
    cases e : graftAt y v c with
    | some d =>
      simp [graftAt.graftAtList, e] at op; subst ds
      simp only [List.flatMap_cons, List.mem_append, ih c List.mem_cons_self d e]; tauto
    | none =>
      simp only [graftAt.graftAtList, e, Option.map_eq_some_iff] at op
      obtain ⟨q, f, eq⟩ := op
      subst ds
      have eqv := rec (fun k hk => ih k (List.mem_cons_of_mem _ hk)) f
      simp only [List.flatMap_cons, List.mem_append, eqv]; tauto

private theorem graft_rows {y v t d} (op : graftAt y (v : RT) t = some d) {u : Option Nat} {tag} :
    tag ∈ labeled u d ↔ tag ∈ labeled u t ∨ tag ∈ labeled (some y) v := by
  induction t using EulerTourTree.Tree.children_ind generalizing d u tag with
  | node k cs ih =>
    by_cases eq : k = y
    · subst k; simp [graftAt] at op; subst d; simp [labeled, or_assoc]
    · simp only [graftAt, eq, ↓reduceIte, Option.map_eq_some_iff] at op
      obtain ⟨ds, e, hd⟩ := op; subst d
      have localEq := graft_list_rows y v (u := some k) cs
        (fun c hc _ h j => ih c hc h (u := some k) (tag := j)) e (tag := tag)
      simp only [labeled, List.mem_cons, localEq]; tauto

/-- Linking a represented root to a vertex of another tree changes only that root’s parent. -/
public theorem link_delta {f : State Nat} (vf : f.Valid) {x y : Nat} {t v : RT}
    (ft : findTree x f.forest = some t) (fv : findTree y f.forest = some v)
    (rt : t.root = x) (sep : x ∉ v.vertices) : Delta f (f.link x y) x (some y) := by
  obtain ⟨ht, xt⟩ := findTree_eq_some_spec ft
  obtain ⟨hv, yv⟩ := findTree_eq_some_spec fv
  obtain ⟨d, hg⟩ := graftAt_eq_some_of_mem (newChild := t) yv
  have rr : rerootAt x t = some t := by cases t; simp [rerootAt, ←rt]
  have eq := State.link_forest_eq ft fv sep rr hg
  have uniqueTree (a b : RT) (ha : a ∈ f.forest) (hb : b ∈ f.forest) (z : Nat) (za : z ∈ a.vertices)
      (zb : z ∈ b.vertices) : a = b := by by_contra ne; exact tree_disjoint vf ha hb ne za zb
  have dom {j : Nat} : (f.link x y).Mem j ↔ f.Mem j := by
    simp only [State.Mem, eq, List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨c, hm, jc⟩
      rcases hm with hm | rfl
      · exact ⟨c, (mem_removeTree.mp (mem_removeTree.mp hm).1).1, jc⟩
      · rcases (mem_vertices_graftAt hg).mp jc with hc | hc
        · exact ⟨v, hv, hc⟩
        · exact ⟨t, ht, hc⟩
    · rintro ⟨c, mem, jc⟩
      by_cases xc : x ∈ c.vertices
      · obtain rfl := uniqueTree c t mem ht x xc xt
        exact ⟨_, .inr rfl, (mem_vertices_graftAt hg).mpr (.inr jc)⟩
      by_cases yc : y ∈ c.vertices
      · obtain rfl := uniqueTree c v mem hv y yc yv
        exact ⟨_, .inr rfl, (mem_vertices_graftAt hg).mpr (.inl jc)⟩
      · exact ⟨c, .inl (mem_removeTree.mpr ⟨mem_removeTree.mpr ⟨mem, yc⟩, xc⟩), jc⟩
  refine ⟨dom, ?_, ?_⟩
  · apply List.mem_flatMap.mpr ⟨d, by rw [eq]; simp, (graft_rows hg (u := none)).mpr (.inr ?_)⟩
    cases t; simp [labeled, ←rt]
  · intro r hr ne; obtain ⟨c, hc, cr⟩ := List.mem_flatMap.mp hr
    rw [eq] at hc
    rcases List.mem_append.mp hc with und | dEq
    · exact List.mem_flatMap.mpr ⟨c, (mem_removeTree.mp (mem_removeTree.mp und).1).1, cr⟩
    · obtain rfl := List.mem_singleton.mp dEq
      rcases (graft_rows hg (u := none) (tag := r)).mp cr with old | tr
      · exact List.mem_flatMap.mpr ⟨v, hv, old⟩
      · exact List.mem_flatMap.mpr ⟨t, ht, (root_swap ne rt).mp tr⟩

end Cslib.Algorithms.Lean.LinkCutTree.SplayForest.Analysis
