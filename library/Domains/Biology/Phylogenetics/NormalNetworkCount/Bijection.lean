/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.NormalNetworkCount.Decorated
import Mathlib.Data.Finite.Perm

/-!
# Normal networks and decorated block tuples

A tree-child network with an indexing of its reticulations and a choice of tree parent for each
of them is the same as a well-formed decorated tuple whose reassembled network is that network.
The blocks are recovered from the network by unfolding the edges between non-reticulations from
each block root; a canonical marked tree is determined by its root, its edges and its marks.

## Main results

* `card_decorated_normal`: $2^k k!$ times the number of normal networks with $k$ reticulations
  on $n$ labelled vertices is the number of well-formed decorated tuples whose network is normal.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulationNetworkCounts

open Digraph.SecondNeighborhood (outDegree)

namespace MarkedTree

variable {μ : Type}

private theorem root_mem_labels (t : MarkedTree μ) : t.root ∈ t.labels := by
  cases t <;> simp [root, labels]

private theorem marks_eq_map (t : MarkedTree μ) :
    t.marks = t.markedVertices.map Prod.fst := by
  induction t with
  | leaf v => rfl
  | node v l r ihl ihr => simp [marks, markedVertices, ihl, ihr]
  | mark m v c ih => simp [marks, markedVertices, ih]

private theorem mem_labels_of_mem_edges {t : MarkedTree μ} {x y : ℕ} (h : (x, y) ∈ t.edges) :
    x ∈ t.labels ∧ y ∈ t.labels := by
  induction t with
  | leaf v => simp [edges] at h
  | node v l r ihl ihr =>
    simp only [edges, List.mem_cons, List.mem_append, Prod.mk.injEq] at h
    simp only [labels, List.mem_cons, List.mem_append]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h | h
    · exact ⟨Or.inl rfl, Or.inr (Or.inl l.root_mem_labels)⟩
    · exact ⟨Or.inl rfl, Or.inr (Or.inr r.root_mem_labels)⟩
    · exact ⟨Or.inr (Or.inl (ihl h).1), Or.inr (Or.inl (ihl h).2)⟩
    · exact ⟨Or.inr (Or.inr (ihr h).1), Or.inr (Or.inr (ihr h).2)⟩
  | mark m v c ih =>
    simp only [edges, List.mem_cons, Prod.mk.injEq] at h
    simp only [labels, List.mem_cons]
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨Or.inl rfl, Or.inr c.root_mem_labels⟩
    · exact ⟨Or.inr (ih h).1, Or.inr (ih h).2⟩

private theorem snd_sublist_labels (t : MarkedTree μ) :
    (t.markedVertices.map Prod.snd).Sublist t.labels := by
  induction t with
  | leaf v => simp [markedVertices]
  | node v l r ihl ihr =>
    simp only [markedVertices, labels, List.map_append]
    exact (ihl.append ihr).cons v
  | mark m v c ih =>
    simp only [markedVertices, labels, List.map_cons]
    exact ih.cons_cons v

private theorem mem_labels_of_mem_markedVertices {t : MarkedTree μ} {m : μ} {x : ℕ}
    (h : (m, x) ∈ t.markedVertices) : x ∈ t.labels :=
  t.snd_sublist_labels.subset (List.mem_map_of_mem (f := Prod.snd) h)

private theorem perm_labels (t : MarkedTree μ) :
    (t.root :: t.edges.map Prod.snd).Perm t.labels := by
  induction t with
  | leaf v => simp [root, edges, labels]
  | node v l r ihl ihr =>
    simp only [root, edges, labels, List.map_cons, List.map_append]
    refine List.Perm.cons v ?_
    refine List.Perm.trans ?_ (ihl.append ihr)
    simp only [List.cons_append]
    refine List.Perm.cons _ ?_
    exact List.perm_middle.symm
  | mark m v c ih =>
    simp only [root, edges, labels, List.map_cons]
    exact ih.cons v

private theorem edges_snd_nodup {t : MarkedTree μ} (hnd : t.labels.Nodup) :
    (t.root :: t.edges.map Prod.snd).Nodup :=
  t.perm_labels.nodup_iff.2 hnd

private theorem not_mem_edges_root {t : MarkedTree μ} (hnd : t.labels.Nodup) (x : ℕ) :
    (x, t.root) ∉ t.edges := fun h =>
  (List.nodup_cons.1 (edges_snd_nodup hnd)).1 (List.mem_map_of_mem (f := Prod.snd) h)

private theorem edges_parent_unique {t : MarkedTree μ} (hnd : t.labels.Nodup) {x x' y : ℕ}
    (h : (x, y) ∈ t.edges) (h' : (x', y) ∈ t.edges) : x = x' := by
  have := List.inj_on_of_nodup_map (List.nodup_cons.1 (edges_snd_nodup hnd)).2 h h' rfl
  exact (Prod.mk.inj this).1

private theorem markedVertices_mark_unique {t : MarkedTree μ} (hnd : t.labels.Nodup)
    {m m' : μ} {x : ℕ} (h : (m, x) ∈ t.markedVertices) (h' : (m', x) ∈ t.markedVertices) :
    m = m' := by
  have := List.inj_on_of_nodup_map (hnd.sublist t.snd_sublist_labels) h h' rfl
  exact (Prod.mk.inj this).1

/-- The unfolding of a child relation `C` and a mark relation `M` from the root of `t`. -/
private inductive Built (C : ℕ → ℕ → Prop) (M : μ → ℕ → Prop) : MarkedTree μ → Prop
  | leaf (v : ℕ) : (∀ m, ¬ M m v) → (∀ w, ¬ C v w) → Built C M (.leaf v)
  | mark (m : μ) (v : ℕ) (c : MarkedTree μ) : M m v → (∀ w, C v w ↔ w = c.root) →
      Built C M c → Built C M (.mark m v c)
  | node (v : ℕ) (l r : MarkedTree μ) : (∀ m, ¬ M m v) → l.root < r.root →
      (∀ w, C v w ↔ w = l.root ∨ w = r.root) → Built C M l → Built C M r →
      Built C M (.node v l r)

variable {C C' : ℕ → ℕ → Prop} {M M' : μ → ℕ → Prop}

private theorem Built.unique (hM : ∀ m m' v, M m v → M m' v → m = m') {t : MarkedTree μ}
    (ht : Built C M t) : ∀ {t' : MarkedTree μ}, Built C M t' → t.root = t'.root → t = t' := by
  induction ht with
  | leaf v hm hc =>
    intro t' ht' hroot
    cases ht' with
    | leaf v' _ _ => simp only [root] at hroot; rw [hroot]
    | mark m' v' c' hm' _ _ =>
      simp only [root] at hroot; subst hroot; exact absurd hm' (hm m')
    | node v' l' r' _ _ hc' _ _ =>
      simp only [root] at hroot; subst hroot; exact absurd ((hc' _).2 (Or.inl rfl)) (hc _)
  | mark m v c hm hc _ ih =>
    intro t' ht' hroot
    cases ht' with
    | leaf v' hm' _ => simp only [root] at hroot; subst hroot; exact absurd hm (hm' m)
    | mark m' v' c' hm' hc' hb' =>
      simp only [root] at hroot; subst hroot
      have h1 : m = m' := hM _ _ _ hm hm'
      have h2 : c'.root = c.root := (hc _).1 ((hc' _).2 rfl)
      rw [h1, ih hb' h2.symm]
    | node v' l' r' hm' _ _ _ _ =>
      simp only [root] at hroot; subst hroot; exact absurd hm (hm' m)
  | node v l r hm hlt hc _ _ ihl ihr =>
    intro t' ht' hroot
    cases ht' with
    | leaf v' _ hc' =>
      simp only [root] at hroot; subst hroot; exact absurd ((hc _).2 (Or.inl rfl)) (hc' _)
    | mark m' v' c' hm' _ _ =>
      simp only [root] at hroot; subst hroot; exact absurd hm' (hm m')
    | node v' l' r' _ hlt' hc' hl' hr' =>
      simp only [root] at hroot; subst hroot
      have a1 := (hc _).1 ((hc' _).2 (Or.inl rfl))
      have a2 := (hc _).1 ((hc' _).2 (Or.inr rfl))
      have a3 := (hc' _).1 ((hc _).2 (Or.inl rfl))
      have a4 := (hc' _).1 ((hc _).2 (Or.inr rfl))
      have e1 : l.root = l'.root := by omega
      have e2 : r.root = r'.root := by omega
      rw [ihl hl' e1, ihr hr' e2]

private theorem Built.exists (P : ℕ → Prop) (hP : ∀ v w, P v → C v w → P w)
    (hshape : ∀ v, P v → ((∀ m, ¬ M m v) ∧ ∀ w, ¬ C v w) ∨
      (∃ m c, M m v ∧ ∀ w, C v w ↔ w = c) ∨
      ((∀ m, ¬ M m v) ∧ ∃ a b, a < b ∧ ∀ w, C v w ↔ w = a ∨ w = b))
    (v : ℕ) (hacc : Acc (fun w v => C v w) v) (hv : P v) :
    ∃ t : MarkedTree μ, t.root = v ∧ Built C M t := by
  induction hacc with
  | intro v _ ih =>
    rcases hshape v hv with ⟨hm, hc⟩ | ⟨m, c, hm, hc⟩ | ⟨hm, a, b, hab, hc⟩
    · exact ⟨.leaf v, rfl, .leaf v hm hc⟩
    · obtain ⟨t, rfl, ht⟩ := ih _ ((hc _).2 rfl) (hP v _ hv ((hc _).2 rfl))
      exact ⟨.mark m v t, rfl, .mark m v t hm hc ht⟩
    · obtain ⟨ta, rfl, hta⟩ := ih _ ((hc _).2 (Or.inl rfl)) (hP v _ hv ((hc _).2 (Or.inl rfl)))
      obtain ⟨tb, rfl, htb⟩ := ih _ ((hc _).2 (Or.inr rfl)) (hP v _ hv ((hc _).2 (Or.inr rfl)))
      exact ⟨.node v ta tb, rfl, .node v ta tb hm hab hc hta htb⟩

private theorem Built.canonical {t : MarkedTree μ} (ht : Built C M t) : t.Canonical := by
  induction ht with
  | leaf v _ _ => trivial
  | mark m v c _ _ _ ih => exact ih
  | node v l r _ hlt _ _ _ ihl ihr => exact ⟨hlt, ihl, ihr⟩

private theorem Built.closed {t : MarkedTree μ} (ht : Built C M t) {x y : ℕ}
    (hx : x ∈ t.labels) (hxy : C x y) : y ∈ t.labels := by
  induction ht with
  | leaf v _ hc =>
    simp only [labels, List.mem_singleton] at hx
    subst hx; exact absurd hxy (hc y)
  | mark m v c _ hc _ ih =>
    simp only [labels, List.mem_cons] at hx ⊢
    rcases hx with rfl | hx
    · rw [(hc y).1 hxy]; exact Or.inr c.root_mem_labels
    · exact Or.inr (ih hx)
  | node v l r _ _ hc _ _ ihl ihr =>
    simp only [labels, List.mem_cons, List.mem_append] at hx ⊢
    rcases hx with rfl | hx | hx
    · rcases (hc y).1 hxy with rfl | rfl
      · exact Or.inr (Or.inl l.root_mem_labels)
      · exact Or.inr (Or.inr r.root_mem_labels)
    · exact Or.inr (Or.inl (ihl hx))
    · exact Or.inr (Or.inr (ihr hx))

private theorem Built.mem_labels {t : MarkedTree μ} (ht : Built C M t) (x : ℕ) :
    x ∈ t.labels ↔ Relation.ReflTransGen C t.root x := by
  constructor
  · intro hx
    induction ht with
    | leaf v _ _ =>
      simp only [labels, List.mem_singleton] at hx
      subst hx; exact Relation.ReflTransGen.refl
    | mark m v c _ hc _ ih =>
      simp only [labels, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head ((hc _).2 rfl) (ih hx)
    | node v l r _ _ hc _ _ ihl ihr =>
      simp only [labels, List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx | hx
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head ((hc _).2 (Or.inl rfl)) (ihl hx)
      · exact Relation.ReflTransGen.head ((hc _).2 (Or.inr rfl)) (ihr hx)
  · intro hx
    induction hx with
    | refl => exact t.root_mem_labels
    | tail _ hyz ih => exact ht.closed ih hyz

private theorem Built.mem_edges {t : MarkedTree μ} (ht : Built C M t) (x y : ℕ) :
    (x, y) ∈ t.edges ↔ C x y ∧ x ∈ t.labels := by
  induction ht with
  | leaf v _ hc =>
    simp only [edges, List.not_mem_nil, labels, List.mem_singleton, false_iff, not_and]
    rintro h rfl; exact hc y h
  | mark m v c _ hc _ ih =>
    simp only [edges, labels, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨h, h'⟩)
      · exact ⟨(hc _).2 rfl, Or.inl rfl⟩
      · exact ⟨h, Or.inr h'⟩
    · rintro ⟨h, rfl | h'⟩
      · exact Or.inl ⟨rfl, (hc y).1 h⟩
      · exact Or.inr ⟨h, h'⟩
  | node v l r _ _ hc _ _ ihl ihr =>
    simp only [edges, labels, List.mem_cons, List.mem_append, Prod.mk.injEq, ihl, ihr]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
      · exact ⟨(hc _).2 (Or.inl rfl), Or.inl rfl⟩
      · exact ⟨(hc _).2 (Or.inr rfl), Or.inl rfl⟩
      · exact ⟨h, Or.inr (Or.inl h')⟩
      · exact ⟨h, Or.inr (Or.inr h')⟩
    · rintro ⟨h, rfl | h' | h'⟩
      · rcases (hc y).1 h with rfl | rfl
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h, h'⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h, h'⟩))

private theorem Built.mem_markedVertices (hM : ∀ m m' v, M m v → M m' v → m = m')
    {t : MarkedTree μ} (ht : Built C M t) (m : μ) (x : ℕ) :
    (m, x) ∈ t.markedVertices ↔ M m x ∧ x ∈ t.labels := by
  induction ht with
  | leaf v hm _ =>
    simp only [markedVertices, List.not_mem_nil, labels, List.mem_singleton, false_iff, not_and]
    rintro h rfl; exact hm m h
  | mark m' v c hm' _ _ ih =>
    simp only [markedVertices, labels, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨h, h'⟩)
      · exact ⟨hm', Or.inl rfl⟩
      · exact ⟨h, Or.inr h'⟩
    · rintro ⟨h, rfl | h'⟩
      · exact Or.inl ⟨hM _ _ _ h hm', rfl⟩
      · exact Or.inr ⟨h, h'⟩
  | node v l r hm _ _ _ _ ihl ihr =>
    simp only [markedVertices, labels, List.mem_cons, List.mem_append, ihl, ihr]
    constructor
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact ⟨h, Or.inr (Or.inl h')⟩
      · exact ⟨h, Or.inr (Or.inr h')⟩
    · rintro ⟨h, rfl | h' | h'⟩
      · exact absurd h (hm m)
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩

private theorem reach_total (hpar : ∀ x x' y, C x y → C x' y → x = x') {a b x : ℕ}
    (ha : Relation.ReflTransGen C a x) (hb : Relation.ReflTransGen C b x) :
    Relation.ReflTransGen C a b ∨ Relation.ReflTransGen C b a := by
  induction ha generalizing b with
  | refl => exact Or.inr hb
  | @tail y z hay hyz ih =>
    rcases Relation.ReflTransGen.cases_tail hb with rfl | ⟨w, hbw, hwz⟩
    · exact Or.inl (hay.tail hyz)
    · rw [← hpar _ _ _ hyz hwz] at hbw
      exact ih hbw

private theorem not_reach_sibling (hacyc : ∀ x, ¬ Relation.TransGen C x x)
    (hpar : ∀ x x' y, C x y → C x' y → x = x') {v a b : ℕ} (ha : C v a) (hb : C v b)
    (hab : a ≠ b) : ¬ Relation.ReflTransGen C a b := by
  intro h
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨u, hau, hub⟩
  · exact hab rfl
  · rw [hpar _ _ _ hub hb] at hau
    exact hacyc v (Relation.TransGen.head' ha hau)

private theorem Built.nodup (hacyc : ∀ x, ¬ Relation.TransGen C x x)
    (hpar : ∀ x x' y, C x y → C x' y → x = x') {t : MarkedTree μ} (ht : Built C M t) :
    t.labels.Nodup := by
  induction ht with
  | leaf v _ _ => simp [labels]
  | mark m v c _ hc hb ih =>
    simp only [labels, List.nodup_cons]
    refine ⟨fun hv => ?_, ih⟩
    exact hacyc v (Relation.TransGen.head' ((hc _).2 rfl) ((hb.mem_labels v).1 hv))
  | node v l r _ hlt hc hl hr ihl ihr =>
    simp only [labels, List.nodup_cons, List.nodup_append, List.mem_append, not_or]
    have hcl : C v l.root := (hc _).2 (Or.inl rfl)
    have hcr : C v r.root := (hc _).2 (Or.inr rfl)
    refine ⟨⟨fun hv => ?_, fun hv => ?_⟩, ihl, ihr, ?_⟩
    · exact hacyc v (Relation.TransGen.head' hcl ((hl.mem_labels v).1 hv))
    · exact hacyc v (Relation.TransGen.head' hcr ((hr.mem_labels v).1 hv))
    · rintro x hxl _ hxr rfl
      rcases reach_total hpar ((hl.mem_labels x).1 hxl) ((hr.mem_labels x).1 hxr) with h | h
      · exact not_reach_sibling hacyc hpar hcl hcr hlt.ne h
      · exact not_reach_sibling hacyc hpar hcr hcl hlt.ne' h

private theorem Built.mv_sub {t : MarkedTree μ} (ht : Built C M t) {m : μ} {x : ℕ}
    (h : (m, x) ∈ t.markedVertices) : M m x := by
  induction ht with
  | leaf v _ _ => simp [markedVertices] at h
  | mark m' v c hm' _ _ ih =>
    simp only [markedVertices, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact hm'
    · exact ih h
  | node v l r _ _ _ _ _ ihl ihr =>
    simp only [markedVertices, List.mem_append] at h
    rcases h with h | h
    · exact ihl h
    · exact ihr h

private theorem Built.marks_nodup (hinj : ∀ m x y, M m x → M m y → x = y) {t : MarkedTree μ}
    (ht : Built C M t) (hnd : t.labels.Nodup) : t.marks.Nodup := by
  rw [marks_eq_map]
  refine List.Nodup.map_on ?_ (List.Nodup.of_map Prod.snd (hnd.sublist t.snd_sublist_labels))
  rintro ⟨m, x⟩ hx ⟨m', y⟩ hy (rfl : m = m')
  rw [hinj m x y (ht.mv_sub hx) (ht.mv_sub hy)]

private theorem Built.congr {t : MarkedTree μ} (ht : Built C M t)
    (hC : ∀ x ∈ t.labels, ∀ y, C x y ↔ C' x y) (hM : ∀ x ∈ t.labels, ∀ m, M m x ↔ M' m x) :
    Built C' M' t := by
  induction ht with
  | leaf v hm hc =>
    have hv : v ∈ (MarkedTree.leaf v : MarkedTree μ).labels := by simp [labels]
    exact .leaf v (fun m h => hm m ((hM v hv m).2 h)) (fun w h => hc w ((hC v hv w).2 h))
  | mark m v c hm hc _ ih =>
    have hv : v ∈ (MarkedTree.mark m v c).labels := by simp [labels]
    refine .mark m v c ((hM v hv m).1 hm) (fun w => (hC v hv w).symm.trans (hc w)) (ih ?_ ?_)
    · intro x hx; exact hC x (by simp [labels, hx])
    · intro x hx; exact hM x (by simp [labels, hx])
  | node v l r hm hlt hc _ _ ihl ihr =>
    have hv : v ∈ (MarkedTree.node v l r).labels := by simp [labels]
    refine .node v l r (fun m h => hm m ((hM v hv m).2 h)) hlt
      (fun w => (hC v hv w).symm.trans (hc w)) (ihl ?_ ?_) (ihr ?_ ?_)
    · intro x hx; exact hC x (by simp [labels, hx])
    · intro x hx; exact hM x (by simp [labels, hx])
    · intro x hx; exact hC x (by simp [labels, hx])
    · intro x hx; exact hM x (by simp [labels, hx])

private theorem built_self (t : MarkedTree μ) (hc : t.Canonical) (hnd : t.labels.Nodup) :
    Built (fun x y => (x, y) ∈ t.edges) (fun m x => (m, x) ∈ t.markedVertices) t := by
  induction t with
  | leaf v => exact .leaf v (by simp [markedVertices]) (by simp [edges])
  | node v l r ihl ihr =>
    simp only [Canonical] at hc
    have hnd' := hnd
    simp only [labels, List.nodup_cons, List.nodup_append, List.mem_append, not_or] at hnd'
    obtain ⟨⟨hvl, hvr⟩, hl, hr, hlr⟩ := hnd'
    refine .node v l r ?_ hc.1 ?_ ((ihl hc.2.1 hl).congr ?_ ?_) ((ihr hc.2.2 hr).congr ?_ ?_)
    · intro m h
      simp only [markedVertices, List.mem_append] at h
      rcases h with h | h
      · exact hvl (mem_labels_of_mem_markedVertices h)
      · exact hvr (mem_labels_of_mem_markedVertices h)
    · intro w
      simp only [edges, List.mem_cons, List.mem_append, Prod.mk.injEq, true_and]
      constructor
      · rintro (h | h | h | h)
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (mem_labels_of_mem_edges h).1 hvl
        · exact absurd (mem_labels_of_mem_edges h).1 hvr
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    · intro x hx y
      simp only [edges, List.mem_cons, List.mem_append, Prod.mk.injEq]
      constructor
      · intro h; exact Or.inr (Or.inr (Or.inl h))
      · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩ | h | h)
        · exact absurd hx hvl
        · exact absurd hx hvl
        · exact h
        · exact absurd rfl (hlr x hx x (mem_labels_of_mem_edges h).1)
    · intro x hx m
      simp only [markedVertices, List.mem_append]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | h)
        · exact h
        · exact absurd rfl (hlr x hx x (mem_labels_of_mem_markedVertices h))
    · intro x hx y
      simp only [edges, List.mem_cons, List.mem_append, Prod.mk.injEq]
      constructor
      · intro h; exact Or.inr (Or.inr (Or.inr h))
      · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩ | h | h)
        · exact absurd hx hvr
        · exact absurd hx hvr
        · exact absurd rfl (hlr x (mem_labels_of_mem_edges h).1 x hx)
        · exact h
    · intro x hx m
      simp only [markedVertices, List.mem_append]
      constructor
      · intro h; exact Or.inr h
      · rintro (h | h)
        · exact absurd rfl (hlr x (mem_labels_of_mem_markedVertices h) x hx)
        · exact h
  | mark m v c ih =>
    simp only [Canonical] at hc
    have hnd' := hnd
    simp only [labels, List.nodup_cons] at hnd'
    obtain ⟨hvc, hcn⟩ := hnd'
    refine .mark m v c (by simp [markedVertices]) ?_ ((ih hc hcn).congr ?_ ?_)
    · intro w
      simp only [edges, List.mem_cons, Prod.mk.injEq, true_and]
      constructor
      · rintro (h | h)
        · exact h
        · exact absurd (mem_labels_of_mem_edges h).1 hvc
      · intro h; exact Or.inl h
    · intro x hx y
      simp only [edges, List.mem_cons, Prod.mk.injEq]
      constructor
      · intro h; exact Or.inr h
      · rintro (⟨rfl, -⟩ | h)
        · exact absurd hx hvc
        · exact h
    · intro x hx m'
      simp only [markedVertices, List.mem_cons, Prod.mk.injEq]
      constructor
      · intro h; exact Or.inr h
      · rintro (⟨-, rfl⟩ | h)
        · exact absurd hx hvc
        · exact h

end MarkedTree

section Network

variable {V : Type*}

private theorem pair_iff {α : Type*} {a b x y w : α} (hx : x = a ∨ x = b) (hy : y = a ∨ y = b)
    (hxy : y ≠ x) : (w = a ∨ w = b ↔ w = x ∨ w = y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · exact Iff.rfl
  · exact or_comm
  · exact absurd rfl hxy

private theorem ncard_setOf_eq_zero [Finite V] (p : V → Prop) :
    {w | p w}.ncard = 0 ↔ ∀ w, ¬ p w := by
  rw [Set.ncard_eq_zero]; simp [Set.eq_empty_iff_forall_notMem]

private theorem ncard_setOf_eq_one (p : V → Prop) :
    {w | p w}.ncard = 1 ↔ ∃ a, ∀ w, p w ↔ w = a := by
  rw [Set.ncard_eq_one]; simp [Set.ext_iff]

private theorem ncard_setOf_eq_two (p : V → Prop) :
    {w | p w}.ncard = 2 ↔ ∃ a b, a ≠ b ∧ ∀ w, p w ↔ w = a ∨ w = b := by
  rw [Set.ncard_eq_two]; simp [Set.ext_iff]

private theorem outDegree_eq_ncard (G : Digraph V) (v : V) :
    outDegree G v = {w | G.Adj v w}.ncard := rfl

variable [Finite V]

private theorem inDegree_eq_ncard (G : Digraph V) (v : V) :
    inDegree G v = {u | G.Adj u v}.ncard := by
  rw [inDegree, ← Nat.card_coe_set_eq]; rfl

private theorem ret_parents {G : Digraph V} {v : V} (hv : IsReticulation G v) :
    ∃ u u', u ≠ u' ∧ ∀ w, G.Adj w v ↔ w = u ∨ w = u' := by
  unfold IsReticulation at hv
  rwa [inDegree_eq_ncard, ncard_setOf_eq_two] at hv

variable {G : Digraph V} {r : V}

private theorem IsTreeChild.no_parent_root (hT : IsTreeChild G r) (u : V) : ¬ G.Adj u r := by
  have h := hT.1.2.2.1
  rw [inDegree_eq_ncard, ncard_setOf_eq_zero] at h
  exact h u

private theorem IsTreeChild.not_ret_root (hT : IsTreeChild G r) : ¬ IsReticulation G r := by
  unfold IsReticulation; rw [hT.1.2.2.1]; omega

private theorem IsTreeChild.ret_child (hT : IsTreeChild G r) {v : V} (hv : IsReticulation G v) :
    ∃ c, ¬ IsReticulation G c ∧ ∀ w, G.Adj v w ↔ w = c := by
  have hvr : v ≠ r := fun h => hT.not_ret_root (h ▸ hv)
  rcases hT.1.2.2.2.2 v hvr with ⟨h1, -⟩ | ⟨-, h2⟩
  · unfold IsReticulation at hv; omega
  · have hne : outDegree G v ≠ 0 := by omega
    rw [outDegree_eq_ncard, ncard_setOf_eq_one] at h2
    obtain ⟨c, hc⟩ := h2
    obtain ⟨w, hw, hwr⟩ := hT.2 v hne
    rw [(hc w).1 hw] at hwr
    exact ⟨c, hwr, hc⟩

private theorem IsTreeChild.nonret_cases (hT : IsTreeChild G r) {v : V}
    (hv : ¬ IsReticulation G v) :
    (∀ w, ¬ G.Adj v w) ∨ ∃ a b, a ≠ b ∧ ∀ w, G.Adj v w ↔ w = a ∨ w = b := by
  by_cases hvr : v = r
  · subst hvr
    have h := hT.1.2.2.2.1
    rw [outDegree_eq_ncard, ncard_setOf_eq_two] at h
    exact Or.inr h
  · rcases hT.1.2.2.2.2 v hvr with ⟨-, h | h⟩ | ⟨h, -⟩
    · rw [outDegree_eq_ncard, ncard_setOf_eq_zero] at h; exact Or.inl h
    · rw [outDegree_eq_ncard, ncard_setOf_eq_two] at h; exact Or.inr h
    · exact absurd h hv

private theorem IsTreeChild.parent_of_ret (hT : IsTreeChild G r) {u v : V}
    (hv : IsReticulation G v) (huv : G.Adj u v) :
    ¬ IsReticulation G u ∧ ∃ c, ¬ IsReticulation G c ∧ ∀ w, G.Adj u w ↔ w = v ∨ w = c := by
  have hu : ¬ IsReticulation G u := by
    intro hu
    obtain ⟨c, hc, hcw⟩ := hT.ret_child hu
    exact hc ((hcw v).1 huv ▸ hv)
  refine ⟨hu, ?_⟩
  rcases hT.nonret_cases hu with h | ⟨a, b, -, h⟩
  · exact absurd huv (h v)
  · have hne : outDegree G u ≠ 0 := by
      rw [outDegree_eq_ncard, Ne, ncard_setOf_eq_zero]; exact fun h' => h' v huv
    obtain ⟨c, huc, hc⟩ := hT.2 u hne
    have hcv : c ≠ v := fun h' => hc (h' ▸ hv)
    exact ⟨c, hc, fun w => (h w).trans (pair_iff ((h v).1 huv) ((h c).1 huc) hcv)⟩

private theorem IsTreeChild.ret_eq_of_parent (hT : IsTreeChild G r) {u v v' : V}
    (hv : IsReticulation G v) (hv' : IsReticulation G v') (h : G.Adj u v) (h' : G.Adj u v') :
    v = v' := by
  obtain ⟨-, c, hc, hcw⟩ := hT.parent_of_ret hv h
  rcases (hcw v').1 h' with rfl | rfl
  · rfl
  · exact absurd hv' hc

private theorem IsTreeChild.parent_unique (hT : IsTreeChild G r) {u u' w : V}
    (hw : ¬ IsReticulation G w) (h : G.Adj u w) (h' : G.Adj u' w) : u = u' := by
  have hwr : w ≠ r := fun e => hT.no_parent_root u (e ▸ h)
  rcases hT.1.2.2.2.2 w hwr with ⟨h1, -⟩ | ⟨h2, -⟩
  · rw [inDegree_eq_ncard, ncard_setOf_eq_one] at h1
    obtain ⟨a, ha⟩ := h1
    exact ((ha u).1 h).trans ((ha u').1 h').symm
  · exact absurd h2 hw

private theorem IsTreeChild.exists_parent (hT : IsTreeChild G r) {w : V} (hw : w ≠ r) :
    ∃ u, G.Adj u w := by
  have h : inDegree G w ≠ 0 := by
    rcases hT.1.2.2.2.2 w hw with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  rw [inDegree_eq_ncard, Ne, ncard_setOf_eq_zero] at h
  exact not_forall_not.1 h

private theorem IsTreeChild.wf (hT : IsTreeChild G r) : WellFounded G.Adj :=
  Digraph.isAcyclic_iff_wellFounded.1 hT.1.1

private theorem IsTreeChild.wf_flip (hT : IsTreeChild G r) :
    WellFounded (fun w v => G.Adj v w) := by
  have hac : (Digraph.mk fun a b => G.Adj b a).IsAcyclic := fun v hv =>
    hT.1.1 v (Relation.transGen_swap.1 hv)
  exact Digraph.isAcyclic_iff_wellFounded.1 hac

end Network

namespace Decorated

variable {k n : ℕ} (d : Decorated k)

private theorem mem_blockList (b : Option (Fin k)) : b ∈ blockList k := by
  cases b <;> simp [blockList]

private theorem mem_allLabels {x : ℕ} :
    x ∈ d.allLabels ↔ (∃ b, x ∈ (d.block b).labels) ∨ ∃ i, d.red i = x := by
  simp [allLabels, mem_blockList]

private theorem mem_allMarks {m : NetMark k} :
    m ∈ d.allMarks ↔ ∃ b, m ∈ (d.block b).marks := by
  simp [allMarks, mem_blockList]

private theorem digraph_adj {u v : Fin n} : (d.digraph n).Adj u v ↔ d.Adj u.1 v.1 := Iff.rfl

variable {d}

private theorem WF.labels_nodup (hd : d.WF n) (b : Option (Fin k)) :
    (d.block b).labels.Nodup :=
  (List.nodup_flatMap.1 (List.nodup_append.1 hd.1).1).1 b (mem_blockList b)

private theorem WF.eq_of_mem (hd : d.WF n) {b b' : Option (Fin k)} {x : ℕ}
    (hx : x ∈ (d.block b).labels) (hx' : x ∈ (d.block b').labels) : b = b' := by
  by_contra hne
  have hp := (List.nodup_flatMap.1 (List.nodup_append.1 hd.1).1).2
  have : Std.Symm (Function.onFun List.Disjoint fun b => (d.block b).labels) :=
    ⟨fun _ _ h => h.symm⟩
  exact hp.forall (mem_blockList b) (mem_blockList b') hne hx hx'

private theorem WF.red_injective (hd : d.WF n) : Function.Injective d.red := fun i j h =>
  List.inj_on_of_nodup_map (List.nodup_append.1 hd.1).2.1 (List.mem_finRange i)
    (List.mem_finRange j) h

private theorem WF.red_not_mem (hd : d.WF n) (i : Fin k) (b : Option (Fin k)) :
    d.red i ∉ (d.block b).labels := fun h =>
  (List.nodup_append.1 hd.1).2.2 _ (List.mem_flatMap.2 ⟨b, mem_blockList b, h⟩) _
    (List.mem_map_of_mem (f := d.red) (List.mem_finRange i)) rfl

private theorem WF.lt (hd : d.WF n) {x : ℕ} (hx : x ∈ d.allLabels) : x < n := by
  have h : x ∈ d.allLabels.toFinset := List.mem_toFinset.2 hx
  rw [hd.2.1] at h
  exact Finset.mem_range.1 h

private theorem WF.mem_of_lt (hd : d.WF n) {x : ℕ} (hx : x < n) : x ∈ d.allLabels := by
  have h : x ∈ Finset.range n := Finset.mem_range.2 hx
  rw [← hd.2.1] at h
  exact List.mem_toFinset.1 h

private theorem WF.lt_of_mem (hd : d.WF n) {x : ℕ} {b : Option (Fin k)}
    (hx : x ∈ (d.block b).labels) : x < n :=
  hd.lt ((mem_allLabels d).2 (Or.inl ⟨b, hx⟩))

private theorem WF.red_lt (hd : d.WF n) (i : Fin k) : d.red i < n :=
  hd.lt ((mem_allLabels d).2 (Or.inr ⟨i, rfl⟩))

private theorem WF.mark_vertex_unique (hd : d.WF n) {m : NetMark k} {x y : ℕ}
    {b b' : Option (Fin k)} (h : (m, x) ∈ (d.block b).markedVertices)
    (h' : (m, y) ∈ (d.block b').markedVertices) : x = y := by
  have hm : ∀ {b x}, (m, x) ∈ (d.block b).markedVertices → m ∈ (d.block b).marks := by
    intro b x h
    rw [MarkedTree.marks_eq_map]
    exact List.mem_map_of_mem (f := Prod.fst) h
  have hp := List.nodup_flatMap.1 hd.2.2.1
  have hbb : b = b' := by
    by_contra hne
    have : Std.Symm (Function.onFun List.Disjoint fun b => (d.block b).marks) :=
      ⟨fun _ _ h => h.symm⟩
    exact hp.2.forall (mem_blockList b) (mem_blockList b') hne (hm h) (hm h')
  subst hbb
  have hnd := hp.1 b (mem_blockList b)
  rw [MarkedTree.marks_eq_map] at hnd
  exact (Prod.mk.inj (List.inj_on_of_nodup_map hnd h h' rfl)).2

private theorem WF.vertex_mark_unique (hd : d.WF n) {m m' : NetMark k} {x : ℕ}
    {b b' : Option (Fin k)} (h : (m, x) ∈ (d.block b).markedVertices)
    (h' : (m', x) ∈ (d.block b').markedVertices) : m = m' := by
  have hbb := hd.eq_of_mem (MarkedTree.mem_labels_of_mem_markedVertices h)
    (MarkedTree.mem_labels_of_mem_markedVertices h')
  subst hbb
  exact MarkedTree.markedVertices_mark_unique (hd.labels_nodup b) h h'

private theorem WF.exists_mark (hd : d.WF n) (m : NetMark k) :
    ∃ b x, (m, x) ∈ (d.block b).markedVertices := by
  obtain ⟨b, hb⟩ := (mem_allMarks d).1 (hd.2.2.2.1 m)
  rw [MarkedTree.marks_eq_map, List.mem_map] at hb
  obtain ⟨⟨m', x⟩, hx, rfl⟩ := hb
  exact ⟨b, x, hx⟩

private theorem WF.adj_red_iff (hd : d.WF n) (x : ℕ) (i : Fin k) :
    d.Adj x (d.red i) ↔ ∃ b, (NetMark.green i, x) ∈ (d.block b).markedVertices ∨
      (NetMark.attach i, x) ∈ (d.block b).markedVertices := by
  constructor
  · rintro (⟨b, hb⟩ | ⟨b, j, hj, hij⟩ | ⟨j, -, hj⟩)
    · exact absurd (MarkedTree.mem_labels_of_mem_edges hb).2 (hd.red_not_mem i b)
    · rw [hd.red_injective hij]; exact ⟨b, hj⟩
    · refine absurd ?_ (hd.red_not_mem i (some j))
      rw [hj]; exact MarkedTree.root_mem_labels _
  · rintro ⟨b, hb⟩
    exact Or.inr (Or.inl ⟨b, i, hb, rfl⟩)

private theorem WF.adj_of_mem_iff (hd : d.WF n) {b : Option (Fin k)} {x y : ℕ}
    (hy : y ∈ (d.block b).labels) :
    d.Adj x y ↔ (x, y) ∈ (d.block b).edges ∨ ∃ i, b = some i ∧ y = (d.block b).root ∧
      x = d.red i := by
  constructor
  · rintro (⟨b', hb'⟩ | ⟨b', i, -, rfl⟩ | ⟨i, rfl, rfl⟩)
    · rw [hd.eq_of_mem hy (MarkedTree.mem_labels_of_mem_edges hb').2]; exact Or.inl hb'
    · exact absurd hy (hd.red_not_mem i b)
    · have hb := hd.eq_of_mem hy (MarkedTree.root_mem_labels _)
      subst hb
      exact Or.inr ⟨i, rfl, rfl, rfl⟩
  · rintro (h | ⟨i, rfl, rfl, rfl⟩)
    · exact Or.inl ⟨b, h⟩
    · exact Or.inr (Or.inr ⟨i, rfl, rfl⟩)

private theorem WF.parent_unique (hd : d.WF n) {b : Option (Fin k)} {x x' y : ℕ}
    (hy : y ∈ (d.block b).labels) (h : d.Adj x y) (h' : d.Adj x' y) : x = x' := by
  rcases (hd.adj_of_mem_iff hy).1 h with h | ⟨i, rfl, rfl, rfl⟩ <;>
    rcases (hd.adj_of_mem_iff hy).1 h' with h' | ⟨j, hj, hj', rfl⟩
  · exact MarkedTree.edges_parent_unique (hd.labels_nodup b) h h'
  · rw [hj'] at h; exact absurd h (MarkedTree.not_mem_edges_root (hd.labels_nodup b) _)
  · exact absurd h' (MarkedTree.not_mem_edges_root (hd.labels_nodup _) _)
  · rw [Option.some_inj.1 hj]

private theorem WF.adj_from_red_iff (hd : d.WF n) (i : Fin k) (y : ℕ) :
    d.Adj (d.red i) y ↔ y = (d.block (some i)).root := by
  constructor
  · rintro (⟨b, hb⟩ | ⟨b, j, hj, -⟩ | ⟨j, hj, rfl⟩)
    · exact absurd (MarkedTree.mem_labels_of_mem_edges hb).1 (hd.red_not_mem i b)
    · rcases hj with hj | hj <;>
        exact absurd (MarkedTree.mem_labels_of_mem_markedVertices hj) (hd.red_not_mem i b)
    · rw [hd.red_injective hj]
  · rintro rfl; exact Or.inr (Or.inr ⟨i, rfl, rfl⟩)

private theorem WF.adj_iff_edges (hd : d.WF n) {b : Option (Fin k)} {x y : ℕ}
    (hx : x ∈ (d.block b).labels) (hy : ∀ i, d.red i ≠ y) :
    d.Adj x y ↔ (x, y) ∈ (d.block b).edges := by
  constructor
  · rintro (⟨b', hb'⟩ | ⟨b', i, -, rfl⟩ | ⟨i, rfl, -⟩)
    · rwa [hd.eq_of_mem hx (MarkedTree.mem_labels_of_mem_edges hb').1]
    · exact absurd rfl (hy i)
    · exact absurd hx (hd.red_not_mem i b)
  · intro h; exact Or.inl ⟨b, h⟩

private theorem WF.isReticulation_iff (hd : d.WF n) (v : Fin n) :
    IsReticulation (d.digraph n) v ↔ ∃ i, d.red i = v.1 := by
  constructor
  · intro hv
    by_contra hne
    rcases (mem_allLabels d).1 (hd.mem_of_lt v.2) with ⟨b, hb⟩ | h
    · obtain ⟨u, u', huu, hw⟩ := ret_parents hv
      exact huu (Fin.ext (hd.parent_unique hb ((hw u).2 (Or.inl rfl))
        ((hw u').2 (Or.inr rfl))))
    · exact hne h
  · rintro ⟨i, hi⟩
    obtain ⟨bg, xg, hg⟩ := hd.exists_mark (NetMark.green i)
    obtain ⟨ba, xa, ha⟩ := hd.exists_mark (NetMark.attach i)
    have hxg := hd.lt_of_mem (MarkedTree.mem_labels_of_mem_markedVertices hg)
    have hxa := hd.lt_of_mem (MarkedTree.mem_labels_of_mem_markedVertices ha)
    unfold IsReticulation
    rw [inDegree_eq_ncard, ncard_setOf_eq_two]
    refine ⟨⟨xg, hxg⟩, ⟨xa, hxa⟩, fun h => ?_, fun w => ?_⟩
    · have h' : xg = xa := congrArg Fin.val h
      subst h'
      exact absurd (hd.vertex_mark_unique hg ha) (by simp)
    · simp only [digraph_adj, ← hi, hd.adj_red_iff, Fin.ext_iff]
      constructor
      · rintro ⟨b, hb | hb⟩
        · exact Or.inl (hd.mark_vertex_unique hb hg)
        · exact Or.inr (hd.mark_vertex_unique hb ha)
      · rintro (h | h)
        · rw [h]; exact ⟨bg, Or.inl hg⟩
        · rw [h]; exact ⟨ba, Or.inr ha⟩

open Classical in
/-- The tree parent recorded by the decorated tuple: the vertex marked `attach i`. -/
private noncomputable def attachVertex (d : Decorated k) (i : Fin k) : ℕ :=
  if h : ∃ x, ∃ b, (NetMark.attach i, x) ∈ (d.block b).markedVertices then h.choose else 0

private theorem WF.attachVertex_spec (hd : d.WF n) (i : Fin k) :
    ∃ b, (NetMark.attach i, d.attachVertex i) ∈ (d.block b).markedVertices := by
  have h : ∃ x, ∃ b, (NetMark.attach i, x) ∈ (d.block b).markedVertices := by
    obtain ⟨b, x, hx⟩ := hd.exists_mark (NetMark.attach i)
    exact ⟨x, b, hx⟩
  rw [attachVertex, dite_eq_left h]
  exact h.choose_spec

private theorem WF.attachVertex_eq (hd : d.WF n) {i : Fin k} {x : ℕ} {b : Option (Fin k)}
    (h : (NetMark.attach i, x) ∈ (d.block b).markedVertices) : d.attachVertex i = x := by
  obtain ⟨b', h'⟩ := hd.attachVertex_spec i
  exact hd.mark_vertex_unique h' h

private theorem WF.attachVertex_lt (hd : d.WF n) (i : Fin k) : d.attachVertex i < n := by
  obtain ⟨b, h⟩ := hd.attachVertex_spec i
  exact hd.lt_of_mem (MarkedTree.mem_labels_of_mem_markedVertices h)

private theorem WF.adj_attachVertex (hd : d.WF n) (i : Fin k) :
    d.Adj (d.attachVertex i) (d.red i) := by
  obtain ⟨b, h⟩ := hd.attachVertex_spec i
  exact (hd.adj_red_iff _ i).2 ⟨b, Or.inr h⟩

/-- The reticulations of the reassembled network, indexed by the tuple. -/
private noncomputable def retEquiv (hd : d.WF n) :
    Fin k ≃ {v : Fin n // IsReticulation (d.digraph n) v} :=
  Equiv.ofBijective (fun i => ⟨⟨d.red i, hd.red_lt i⟩, (hd.isReticulation_iff _).2 ⟨i, rfl⟩⟩)
    ⟨fun i j h => hd.red_injective (congrArg (fun v => v.1.1) h), fun v => by
      obtain ⟨i, hi⟩ := (hd.isReticulation_iff v.1).1 v.2
      exact ⟨i, Subtype.ext (Fin.ext hi)⟩⟩

/-- The same indexing, for a graph equal to the reassembled network. -/
private noncomputable def retEquivOf (hd : d.WF n) {G : Digraph (Fin n)}
    (hG : d.digraph n = G) : Fin k ≃ {v : Fin n // IsReticulation G v} :=
  (retEquiv hd).trans (Equiv.subtypeEquivRight (fun v => by rw [hG]))

private theorem retEquivOf_apply (hd : d.WF n) {G : Digraph (Fin n)} (hG : d.digraph n = G)
    (i : Fin k) : ((retEquivOf hd hG i).1 : ℕ) = d.red i := rfl

private theorem retEquivOf_symm (hd : d.WF n) {G : Digraph (Fin n)} (hG : d.digraph n = G)
    (v : {v : Fin n // IsReticulation G v}) : d.red ((retEquivOf hd hG).symm v) = v.1.1 := by
  rw [← retEquivOf_apply hd hG, Equiv.apply_symm_apply]

/-- The tree parents recorded by the tuple. -/
private noncomputable def parentOf (hd : d.WF n) {G : Digraph (Fin n)} (hG : d.digraph n = G)
    (v : {v : Fin n // IsReticulation G v}) : {u : Fin n // G.Adj u v.1} :=
  ⟨⟨d.attachVertex ((retEquivOf hd hG).symm v), hd.attachVertex_lt _⟩, by
    have key : ∀ u w : Fin n, G.Adj u w ↔ d.Adj u.1 w.1 := fun u w => by rw [← hG]; rfl
    rw [key, ← retEquivOf_symm hd hG v]
    exact hd.adj_attachVertex _⟩

end Decorated

section Construction

variable {k n : ℕ} (G : Digraph (Fin n)) (e : Fin k ≃ {v : Fin n // IsReticulation G v})
  (f : ∀ v : {v : Fin n // IsReticulation G v}, {u : Fin n // G.Adj u v.1})

/-- The tree parent of the `i`-th reticulation. -/
private def tpar (i : Fin k) : Fin n := (f (e i)).1

open Classical in
/-- The pointer parent of the `i`-th reticulation. -/
private noncomputable def ppar (i : Fin k) : Fin n :=
  if h : ∃ u, G.Adj u (e i).1 ∧ u ≠ tpar G e f i then h.choose else (e i).1

open Classical in
/-- The child of the `i`-th reticulation. -/
private noncomputable def rchild (i : Fin k) : Fin n :=
  if h : ∃ c, G.Adj (e i).1 c then h.choose else (e i).1

/-- The edges between non-reticulations, on labels. -/
private def CN (x y : ℕ) : Prop :=
  ∃ a b : Fin n, a.1 = x ∧ b.1 = y ∧ G.Adj a b ∧ ¬ IsReticulation G a ∧ ¬ IsReticulation G b

/-- The marks of the vertices. -/
private def MK : NetMark k → Fin n → Prop
  | .attach i, a => a = tpar G e f i
  | .green i, a => a = ppar G e f i

/-- The marks of the vertices, on labels. -/
private def MN (m : NetMark k) (x : ℕ) : Prop := ∃ a : Fin n, a.1 = x ∧ MK G e f m a

/-- The labels of non-reticulations. -/
private def Dom (x : ℕ) : Prop := ∃ a : Fin n, a.1 = x ∧ ¬ IsReticulation G a

/-- The roots of the blocks. -/
private noncomputable def broot (r : Fin n) : Option (Fin k) → Fin n
  | none => r
  | some i => rchild G e i

open Classical in
/-- The blocks. -/
private noncomputable def btree (r : Fin n) (b : Option (Fin k)) : MarkedTree (NetMark k) :=
  if h : ∃ t : MarkedTree (NetMark k), t.root = (broot G e r b).1 ∧
      MarkedTree.Built (CN G) (MN G e f) t then h.choose else .leaf 0

/-- The decorated tuple of a network with indexed reticulations and chosen tree parents. -/
private noncomputable def construct (r : Fin n) : Decorated k :=
  ⟨btree G e f r, fun i => (e i).1.1⟩

variable {G e f} {r : Fin n}

private theorem tpar_adj (i : Fin k) : G.Adj (tpar G e f i) (e i).1 := (f (e i)).2

private theorem ppar_spec (i : Fin k) :
    G.Adj (ppar G e f i) (e i).1 ∧ ppar G e f i ≠ tpar G e f i := by
  have h : ∃ u, G.Adj u (e i).1 ∧ u ≠ tpar G e f i := by
    obtain ⟨u, u', huu, hw⟩ := ret_parents (e i).2
    by_cases hu : u = tpar G e f i
    · exact ⟨u', (hw u').2 (Or.inr rfl), fun h => huu (hu.trans h.symm)⟩
    · exact ⟨u, (hw u).2 (Or.inl rfl), hu⟩
  rw [ppar, dite_eq_left h]
  exact h.choose_spec

private theorem parents_iff (i : Fin k) (w : Fin n) :
    G.Adj w (e i).1 ↔ w = tpar G e f i ∨ w = ppar G e f i := by
  obtain ⟨u, u', -, hw⟩ := ret_parents (e i).2
  exact (hw w).trans
    (pair_iff ((hw _).1 (tpar_adj i)) ((hw _).1 (ppar_spec i).1) (ppar_spec i).2)

private theorem tpar_not_ret (hT : IsTreeChild G r) (i : Fin k) :
    ¬ IsReticulation G (tpar G e f i) :=
  (hT.parent_of_ret (e i).2 (tpar_adj i)).1

private theorem ppar_not_ret (hT : IsTreeChild G r) (i : Fin k) :
    ¬ IsReticulation G (ppar G e f i) :=
  (hT.parent_of_ret (e i).2 (ppar_spec i).1).1

private theorem rchild_spec (hT : IsTreeChild G r) (i : Fin k) :
    ¬ IsReticulation G (rchild G e i) ∧ ∀ w, G.Adj (e i).1 w ↔ w = rchild G e i := by
  obtain ⟨c, hc, hw⟩ := hT.ret_child (e i).2
  have h : ∃ c, G.Adj (e i).1 c := ⟨c, (hw c).2 rfl⟩
  have hrc : rchild G e i = c := by
    rw [rchild, dite_eq_left h]; exact (hw _).1 h.choose_spec
  rw [hrc]; exact ⟨hc, hw⟩

private theorem ret_iff (v : Fin n) : IsReticulation G v ↔ ∃ i, (e i).1 = v :=
  ⟨fun h => ⟨e.symm ⟨v, h⟩, by simp⟩, fun ⟨i, hi⟩ => hi ▸ (e i).2⟩

private theorem MK_inj (m : NetMark k) {a a' : Fin n} (h : MK G e f m a) (h' : MK G e f m a') :
    a = a' := by
  cases m with
  | attach i => exact (show a = tpar G e f i from h).trans (show a' = tpar G e f i from h').symm
  | green i => exact (show a = ppar G e f i from h).trans (show a' = ppar G e f i from h').symm

private theorem MK_adj {m : NetMark k} {a : Fin n} (h : MK G e f m a) :
    ∃ i, G.Adj a (e i).1 ∧ (m = .attach i ∨ m = .green i) := by
  cases m with
  | attach i =>
    exact ⟨i, by rw [show a = tpar G e f i from h]; exact tpar_adj i, Or.inl rfl⟩
  | green i =>
    exact ⟨i, by rw [show a = ppar G e f i from h]; exact (ppar_spec i).1, Or.inr rfl⟩

private theorem MK_fun (hT : IsTreeChild G r) {m m' : NetMark k} {a : Fin n}
    (h : MK G e f m a) (h' : MK G e f m' a) : m = m' := by
  obtain ⟨i, hi, hm⟩ := MK_adj h
  obtain ⟨j, hj, hm'⟩ := MK_adj h'
  have hij : i = j := e.injective (Subtype.ext (hT.ret_eq_of_parent (e i).2 (e j).2 hi hj))
  subst hij
  rcases hm with rfl | rfl <;> rcases hm' with rfl | rfl
  · rfl
  · exact absurd ((show a = tpar G e f i from h).symm.trans (show a = ppar G e f i from h'))
      (ppar_spec i).2.symm
  · exact absurd ((show a = ppar G e f i from h).symm.trans (show a = tpar G e f i from h'))
      (ppar_spec i).2
  · rfl

private theorem MN_inj (m : NetMark k) {x y : ℕ} (h : MN G e f m x) (h' : MN G e f m y) :
    x = y := by
  obtain ⟨a, rfl, ha⟩ := h
  obtain ⟨b, rfl, hb⟩ := h'
  rw [MK_inj m ha hb]

private theorem MN_fun (hT : IsTreeChild G r) {m m' : NetMark k} {x : ℕ} (h : MN G e f m x)
    (h' : MN G e f m' x) : m = m' := by
  obtain ⟨a, rfl, ha⟩ := h
  obtain ⟨b, hb, hb'⟩ := h'
  rw [Fin.ext hb] at hb'
  exact MK_fun hT ha hb'

private theorem CN_val {a b : Fin n} :
    CN G a.1 b.1 ↔ G.Adj a b ∧ ¬ IsReticulation G a ∧ ¬ IsReticulation G b := by
  constructor
  · rintro ⟨a', b', ha, hb, h⟩
    rwa [Fin.ext ha, Fin.ext hb] at h
  · intro h; exact ⟨a, b, rfl, rfl, h⟩

private theorem CN_dom {x y : ℕ} (h : CN G x y) : Dom G y := by
  obtain ⟨-, b, -, rfl, -, -, hb⟩ := h
  exact ⟨b, rfl, hb⟩

private theorem CN_transGen {x y : ℕ} (h : Relation.TransGen (CN G) x y) :
    ∃ a b : Fin n, a.1 = x ∧ b.1 = y ∧ Relation.TransGen G.Adj a b := by
  induction h with
  | single h =>
    obtain ⟨a, b, ha, hb, h, -, -⟩ := h
    exact ⟨a, b, ha, hb, .single h⟩
  | tail _ h ih =>
    obtain ⟨a, b, ha, hb, hab⟩ := ih
    obtain ⟨b', c, hb', hc, h, -, -⟩ := h
    have : b' = b := Fin.ext (hb'.trans hb.symm)
    subst this
    exact ⟨a, c, ha, hc, hab.tail h⟩

private theorem CN_acyclic (hT : IsTreeChild G r) (x : ℕ) : ¬ Relation.TransGen (CN G) x x := by
  intro h
  obtain ⟨a, b, ha, hb, hab⟩ := CN_transGen h
  have : b = a := Fin.ext (hb.trans ha.symm)
  subst this
  exact hT.1.1 b hab

private theorem CN_parent (hT : IsTreeChild G r) {x x' y : ℕ} (h : CN G x y) (h' : CN G x' y) :
    x = x' := by
  obtain ⟨a, b, rfl, rfl, hab, -, hb⟩ := h
  obtain ⟨a', b', rfl, hb', hab', -, -⟩ := h'
  rw [Fin.ext hb'] at hab'
  rw [hT.parent_unique hb hab hab']

private theorem acc_CN (hT : IsTreeChild G r) (x : ℕ) : Acc (fun w v => CN G v w) x := by
  by_cases hx : x < n
  · suffices h : ∀ a : Fin n, Acc (fun w v => CN G v w) a.1 from h ⟨x, hx⟩
    intro a
    induction a using hT.wf_flip.induction with
    | _ a ih =>
      refine Acc.intro _ fun w hw => ?_
      obtain ⟨a', b, ha', rfl, hab, -, -⟩ := hw
      rw [Fin.ext ha'] at hab
      exact ih b hab
  · refine Acc.intro _ fun w hw => ?_
    obtain ⟨a, b, ha, -⟩ := hw
    exact (hx (ha ▸ a.2)).elim

private theorem shape (hT : IsTreeChild G r) (x : ℕ) (hx : Dom G x) :
    ((∀ m, ¬ MN G e f m x) ∧ ∀ w, ¬ CN G x w) ∨
      (∃ m c, MN G e f m x ∧ ∀ w, CN G x w ↔ w = c) ∨
      ((∀ m, ¬ MN G e f m x) ∧ ∃ a b, a < b ∧ ∀ w, CN G x w ↔ w = a ∨ w = b) := by
  obtain ⟨a, rfl, ha⟩ := hx
  have hCN : ∀ w, CN G a.1 w ↔ ∃ b : Fin n, b.1 = w ∧ G.Adj a b ∧ ¬ IsReticulation G b := by
    intro w
    constructor
    · rintro ⟨a', b, ha', hb, h, -, hbr⟩
      rw [Fin.ext ha'] at h
      exact ⟨b, hb, h, hbr⟩
    · rintro ⟨b, hb, h, hbr⟩
      exact ⟨a, b, rfl, hb, h, ha, hbr⟩
  by_cases hm : ∃ m, MK G e f m a
  · obtain ⟨m, hm⟩ := hm
    obtain ⟨i, hi, -⟩ := MK_adj hm
    obtain ⟨-, c, hc, hcw⟩ := hT.parent_of_ret (e i).2 hi
    refine Or.inr (Or.inl ⟨m, c.1, ⟨a, rfl, hm⟩, fun w => ?_⟩)
    rw [hCN]
    constructor
    · rintro ⟨b, rfl, hb, hbr⟩
      rcases (hcw b).1 hb with rfl | rfl
      · exact absurd (e i).2 hbr
      · rfl
    · rintro rfl
      exact ⟨c, rfl, (hcw c).2 (Or.inr rfl), hc⟩
  · have hm' : ∀ m, ¬ MN G e f m a.1 := by
      rintro m ⟨a', ha', h⟩
      rw [Fin.ext ha'] at h
      exact hm ⟨m, h⟩
    rcases hT.nonret_cases ha with h | ⟨b, c, hbc, h⟩
    · refine Or.inl ⟨hm', fun w hw => ?_⟩
      obtain ⟨b, -, hb, -⟩ := (hCN w).1 hw
      exact h b hb
    · have hnr : ∀ u, G.Adj a u → ¬ IsReticulation G u := by
        intro u hu hur
        obtain ⟨i, rfl⟩ := (ret_iff (e := e) u).1 hur
        rcases (parents_iff (f := f) i a).1 hu with h' | h'
        · exact hm ⟨.attach i, h'⟩
        · exact hm ⟨.green i, h'⟩
      have key : ∀ w, CN G a.1 w ↔ w = b.1 ∨ w = c.1 := by
        intro w
        rw [hCN]
        constructor
        · rintro ⟨u, rfl, hu, -⟩
          rcases (h u).1 hu with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨b, rfl, (h b).2 (Or.inl rfl), hnr b ((h b).2 (Or.inl rfl))⟩
          · exact ⟨c, rfl, (h c).2 (Or.inr rfl), hnr c ((h c).2 (Or.inr rfl))⟩
      refine Or.inr (Or.inr ⟨hm', ?_⟩)
      rcases lt_or_gt_of_ne (fun h' => hbc (Fin.ext h')) with hlt | hlt
      · exact ⟨b.1, c.1, hlt, key⟩
      · exact ⟨c.1, b.1, hlt, fun w => (key w).trans or_comm⟩

private theorem broot_dom (hT : IsTreeChild G r) (b : Option (Fin k)) :
    Dom G (broot G e r b).1 := by
  cases b with
  | none => exact ⟨r, rfl, hT.not_ret_root⟩
  | some i => exact ⟨rchild G e i, rfl, (rchild_spec hT i).1⟩

private theorem btree_spec (hT : IsTreeChild G r) (b : Option (Fin k)) :
    (btree G e f r b).root = (broot G e r b).1 ∧
      MarkedTree.Built (CN G) (MN G e f) (btree G e f r b) := by
  have h : ∃ t : MarkedTree (NetMark k), t.root = (broot G e r b).1 ∧
      MarkedTree.Built (CN G) (MN G e f) t :=
    MarkedTree.Built.exists (Dom G) (fun _ _ _ h => CN_dom h) (shape hT) _ (acc_CN hT _)
      (broot_dom hT b)
  rw [btree, dite_eq_left h]
  exact h.choose_spec

private theorem broot_no_parent (hT : IsTreeChild G r) (b : Option (Fin k)) (x : ℕ) :
    ¬ CN G x (broot G e r b).1 := by
  rintro ⟨a, c, -, hc, h, ha, -⟩
  have hc' : c = broot G e r b := Fin.ext hc
  subst hc'
  cases b with
  | none => exact hT.no_parent_root a h
  | some i =>
    have := hT.parent_unique (rchild_spec hT i).1 h (((rchild_spec hT i).2 _).2 rfl)
    rw [this] at ha
    exact ha (e i).2

private theorem broot_injective (hT : IsTreeChild G r) {b b' : Option (Fin k)}
    (h : broot G e r b = broot G e r b') : b = b' := by
  rcases b with _ | i <;> rcases b' with _ | j
  · rfl
  · change r = rchild G e j at h
    have h1 : G.Adj (e j).1 (rchild G e j) := ((rchild_spec hT j).2 _).2 rfl
    rw [← h] at h1
    exact absurd h1 (hT.no_parent_root _)
  · change rchild G e i = r at h
    have h1 : G.Adj (e i).1 (rchild G e i) := ((rchild_spec hT i).2 _).2 rfl
    rw [h] at h1
    exact absurd h1 (hT.no_parent_root _)
  · change rchild G e i = rchild G e j at h
    have h1 : G.Adj (e i).1 (rchild G e i) := ((rchild_spec hT i).2 _).2 rfl
    have h2 : G.Adj (e j).1 (rchild G e j) := ((rchild_spec hT j).2 _).2 rfl
    rw [h] at h1
    rw [e.injective (Subtype.ext (hT.parent_unique (rchild_spec hT j).1 h1 h2))]

private theorem mem_btree_iff (hT : IsTreeChild G r) (b : Option (Fin k)) (x : ℕ) :
    x ∈ (btree G e f r b).labels ↔ Relation.ReflTransGen (CN G) (broot G e r b).1 x := by
  rw [(btree_spec hT b).2.mem_labels, (btree_spec hT b).1]

private theorem dom_of_mem (hT : IsTreeChild G r) {b : Option (Fin k)} {x : ℕ}
    (hx : x ∈ (btree G e f r b).labels) : Dom G x := by
  rw [mem_btree_iff hT] at hx
  induction hx with
  | refl => exact broot_dom hT b
  | tail _ h _ => exact CN_dom h

private theorem btree_eq_of_mem (hT : IsTreeChild G r) {b b' : Option (Fin k)} {x : ℕ}
    (hx : x ∈ (btree G e f r b).labels) (hx' : x ∈ (btree G e f r b').labels) : b = b' := by
  rw [mem_btree_iff hT] at hx hx'
  have key : ∀ {b b' : Option (Fin k)},
      Relation.ReflTransGen (CN G) (broot G e r b).1 (broot G e r b').1 → b = b' := by
    intro b b' h
    rcases Relation.ReflTransGen.cases_tail h with h | ⟨c, -, hc⟩
    · exact (broot_injective hT (Fin.ext h)).symm
    · exact absurd hc (broot_no_parent hT b' c)
  rcases MarkedTree.reach_total (C := CN G) (fun _ _ _ h h' => CN_parent hT h h') hx hx' with
      h | h
  · exact key h
  · exact (key h).symm

private theorem covered (hT : IsTreeChild G r) (a : Fin n) (ha : ¬ IsReticulation G a) :
    ∃ b, a.1 ∈ (btree G e f r b).labels := by
  simp only [mem_btree_iff hT]
  induction a using hT.wf.induction with
  | _ a ih =>
    by_cases har : a = r
    · subst har; exact ⟨none, Relation.ReflTransGen.refl⟩
    · obtain ⟨u, hu⟩ := hT.exists_parent har
      by_cases hur : IsReticulation G u
      · obtain ⟨i, rfl⟩ := (ret_iff (e := e) u).1 hur
        refine ⟨some i, ?_⟩
        rw [((rchild_spec hT i).2 a).1 hu]
        exact Relation.ReflTransGen.refl
      · obtain ⟨b, hb⟩ := ih u hu hur
        exact ⟨b, hb.tail (CN_val.2 ⟨hu, hur, ha⟩)⟩

private theorem btree_nodup (hT : IsTreeChild G r) (b : Option (Fin k)) :
    (btree G e f r b).labels.Nodup :=
  (btree_spec hT b).2.nodup (CN_acyclic hT) (fun _ _ _ => CN_parent hT)

private theorem btree_mem_mv (hT : IsTreeChild G r) (b : Option (Fin k)) (m : NetMark k)
    (x : ℕ) : (m, x) ∈ (btree G e f r b).markedVertices ↔
      MN G e f m x ∧ x ∈ (btree G e f r b).labels :=
  MarkedTree.Built.mem_markedVertices (C := CN G) (M := MN G e f)
    (fun _ _ _ h h' => MN_fun hT h h') (btree_spec hT b).2 m x

private theorem btree_mem_edges (hT : IsTreeChild G r) (b : Option (Fin k)) (x y : ℕ) :
    (x, y) ∈ (btree G e f r b).edges ↔ CN G x y ∧ x ∈ (btree G e f r b).labels :=
  (btree_spec hT b).2.mem_edges x y

private theorem construct_WF (hT : IsTreeChild G r) : (construct G e f r).WF n := by
  have hbl : (Decorated.blockList k).Nodup :=
    List.nodup_cons.2 ⟨by simp, (List.nodup_finRange k).map (Option.some_injective _)⟩
  have hred : ∀ i b, (e i).1.1 ∉ (btree G e f r b).labels := by
    intro i b h
    obtain ⟨a, ha, har⟩ := dom_of_mem hT h
    rw [Fin.ext ha] at har
    exact har (e i).2
  have hmv : ∀ {b m}, m ∈ (btree G e f r b).marks →
      ∃ x, MN G e f m x ∧ x ∈ (btree G e f r b).labels := by
    intro b m hm
    rw [MarkedTree.marks_eq_map, List.mem_map] at hm
    obtain ⟨⟨m', x⟩, hx, rfl⟩ := hm
    exact ⟨x, (btree_mem_mv hT b _ _).1 hx⟩
  refine ⟨?_, ?_, ?_, ?_, fun b => (btree_spec hT b).2.canonical⟩
  · refine List.nodup_append.2 ⟨List.nodup_flatMap.2 ⟨fun b _ => btree_nodup hT b, ?_⟩, ?_, ?_⟩
    · exact hbl.pairwise_of_forall_ne fun b _ b' _ hne x hx hx' =>
        hne (btree_eq_of_mem hT hx hx')
    · exact (List.nodup_finRange k).map fun i j h => e.injective (Subtype.ext (Fin.ext h))
    · intro x hx y hy hxy
      obtain ⟨b, -, hb⟩ := List.mem_flatMap.1 hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
      exact hred i b ((show x = (e i).1.1 from hxy) ▸ hb)
  · ext x
    rw [List.mem_toFinset, Finset.mem_range, Decorated.mem_allLabels]
    constructor
    · rintro (⟨b, hb⟩ | ⟨i, rfl⟩)
      · obtain ⟨a, rfl, -⟩ := dom_of_mem hT hb; exact a.2
      · exact (e i).1.2
    · intro hx
      by_cases h : IsReticulation G ⟨x, hx⟩
      · obtain ⟨i, hi⟩ := (ret_iff (e := e) _).1 h
        exact Or.inr ⟨i, congrArg Fin.val hi⟩
      · exact Or.inl (covered hT ⟨x, hx⟩ h)
  · refine List.nodup_flatMap.2 ⟨fun b _ => (btree_spec hT b).2.marks_nodup
      (fun m _ _ => MN_inj m) (btree_nodup hT b), ?_⟩
    refine hbl.pairwise_of_forall_ne fun b _ b' _ hne m hm hm' => hne ?_
    obtain ⟨x, hx, hxb⟩ := hmv hm
    obtain ⟨y, hy, hyb⟩ := hmv hm'
    rw [MN_inj m hx hy] at hxb
    exact btree_eq_of_mem hT hxb hyb
  · intro m
    rw [Decorated.mem_allMarks]
    obtain ⟨a, ha, har⟩ : ∃ a : Fin n, MK G e f m a ∧ ¬ IsReticulation G a := by
      cases m with
      | attach i => exact ⟨tpar G e f i, rfl, tpar_not_ret hT i⟩
      | green i => exact ⟨ppar G e f i, rfl, ppar_not_ret hT i⟩
    obtain ⟨b, hb⟩ := covered hT a har
    refine ⟨b, ?_⟩
    rw [MarkedTree.marks_eq_map]
    exact List.mem_map_of_mem (f := Prod.fst) ((btree_mem_mv hT b m a.1).2 ⟨⟨a, rfl, ha⟩, hb⟩)

private theorem construct_adj (hT : IsTreeChild G r) (a b : Fin n) :
    (construct G e f r).Adj a.1 b.1 ↔ G.Adj a b := by
  have hE := btree_mem_edges (e := e) (f := f) hT
  have hM := btree_mem_mv (e := e) (f := f) hT
  constructor
  · rintro (⟨β, hβ⟩ | ⟨β, i, hi, hb⟩ | ⟨i, ha, hb⟩)
    · exact (CN_val.1 ((hE β _ _).1 hβ).1).1
    · have hb' : b = (e i).1 := Fin.ext hb
      subst hb'
      rcases hi with hi | hi
      · obtain ⟨a', ha', h⟩ := ((hM β _ _).1 hi).1
        rw [Fin.ext ha'] at h
        rw [show a = ppar G e f i from h]
        exact (ppar_spec i).1
      · obtain ⟨a', ha', h⟩ := ((hM β _ _).1 hi).1
        rw [Fin.ext ha'] at h
        rw [show a = tpar G e f i from h]
        exact tpar_adj i
    · have ha' : a = (e i).1 := Fin.ext ha
      have hb' : b = rchild G e i :=
        Fin.ext (hb.trans (btree_spec (e := e) (f := f) hT (some i)).1)
      rw [ha', hb']
      exact ((rchild_spec hT i).2 _).2 rfl
  · intro h
    by_cases hb : IsReticulation G b
    · obtain ⟨i, rfl⟩ := (ret_iff (e := e) b).1 hb
      obtain ⟨β, hβ⟩ := covered (f := f) hT a (hT.parent_of_ret (e i).2 h).1
      refine Or.inr (Or.inl ⟨β, i, ?_, rfl⟩)
      rcases (parents_iff (f := f) i a).1 h with h' | h'
      · exact Or.inr ((hM β _ _).2 ⟨⟨a, rfl, h'⟩, hβ⟩)
      · exact Or.inl ((hM β _ _).2 ⟨⟨a, rfl, h'⟩, hβ⟩)
    · by_cases ha : IsReticulation G a
      · obtain ⟨i, rfl⟩ := (ret_iff (e := e) a).1 ha
        refine Or.inr (Or.inr ⟨i, rfl, ?_⟩)
        change b.1 = (btree G e f r (some i)).root
        rw [(btree_spec hT (some i)).1, ((rchild_spec hT i).2 b).1 h]
        rfl
      · obtain ⟨β, hβ⟩ := covered (f := f) hT a ha
        exact Or.inl ⟨β, (hE β _ _).2 ⟨CN_val.2 ⟨h, ha, hb⟩, hβ⟩⟩

private theorem construct_digraph (hT : IsTreeChild G r) : (construct G e f r).digraph n = G :=
  Digraph.ext (funext₂ fun a b => propext (construct_adj hT a b))

private theorem construct_rootLabel (hT : IsTreeChild G r) :
    (construct G e f r).rootLabel = r.1 :=
  (btree_spec hT none).1

private theorem retEquivOf_construct (hT : IsTreeChild G r) :
    Decorated.retEquivOf (construct_WF (e := e) (f := f) hT)
      (construct_digraph (e := e) (f := f) hT) = e :=
  Equiv.ext fun _ => Subtype.ext (Fin.ext rfl)

private theorem attachVertex_construct (hT : IsTreeChild G r) (i : Fin k) :
    (construct G e f r).attachVertex i = (tpar G e f i).1 := by
  obtain ⟨b, hb⟩ := covered (f := f) hT _ (tpar_not_ret hT i)
  exact (construct_WF hT).attachVertex_eq
    ((btree_mem_mv hT b _ _).2 ⟨⟨_, rfl, rfl⟩, hb⟩)

private theorem parentOf_construct (hT : IsTreeChild G r) :
    Decorated.parentOf (construct_WF (e := e) (f := f) hT)
      (construct_digraph (e := e) (f := f) hT) = f := by
  funext v
  apply Subtype.ext
  apply Fin.ext
  change (construct G e f r).attachVertex ((Decorated.retEquivOf (construct_WF (e := e) (f := f) hT)
    (construct_digraph (e := e) (f := f) hT)).symm v) = _
  rw [retEquivOf_construct hT, attachVertex_construct hT, tpar, Equiv.apply_symm_apply]

private theorem construct_dataOf (hT : IsTreeChild G r) {d : Decorated k} (hd : d.WF n)
    (hG : d.digraph n = G) (hr : d.rootLabel = r.1) :
    construct G (Decorated.retEquivOf hd hG) (Decorated.parentOf hd hG) r = d := by
  set e' := Decorated.retEquivOf hd hG with he'
  set f' := Decorated.parentOf hd hG with hf'
  have key : ∀ u w : Fin n, G.Adj u w ↔ d.Adj u.1 w.1 := fun u w => by rw [← hG]; rfl
  have hret : ∀ v : Fin n, IsReticulation G v ↔ ∃ i, d.red i = v.1 := fun v => by
    rw [← hG]; exact hd.isReticulation_iff v
  have hred : ∀ i, ((e' i).1 : ℕ) = d.red i := fun i => rfl
  have htpar : ∀ i, (tpar G e' f' i).1 = d.attachVertex i := fun i => by
    change d.attachVertex (e'.symm (e' i)) = _
    rw [Equiv.symm_apply_apply]
  have hppar : ∀ i b x, (NetMark.green i, x) ∈ (d.block b).markedVertices →
      (ppar G e' f' i).1 = x := by
    intro i b x hx
    have hxn : x < n := hd.lt_of_mem (MarkedTree.mem_labels_of_mem_markedVertices hx)
    have hadj : G.Adj ⟨x, hxn⟩ (e' i).1 := by
      rw [key, hred]; exact (hd.adj_red_iff x i).2 ⟨b, Or.inl hx⟩
    rcases (parents_iff (f := f') i ⟨x, hxn⟩).1 hadj with h | h
    · exfalso
      have hxa : x = d.attachVertex i := by rw [← htpar i, ← h]
      obtain ⟨b', hb'⟩ := hd.attachVertex_spec i
      rw [← hxa] at hb'
      exact absurd (hd.vertex_mark_unique hx hb') (by simp)
    · rw [← h]
  have hroot : ∀ b, (d.block b).root = (broot G e' r b).1 := by
    intro b
    cases b with
    | none => exact hr
    | some i =>
      have h1 := ((rchild_spec hT i).2 (rchild G e' i)).2 rfl
      rw [key, hred] at h1
      exact ((hd.adj_from_red_iff i _).1 h1).symm
  have hbuilt : ∀ b, MarkedTree.Built (CN G) (MN G e' f') (d.block b) := by
    intro b
    refine (MarkedTree.built_self _ (hd.2.2.2.2 b) (hd.labels_nodup b)).congr ?_ ?_
    · intro x hx y
      have hxn := hd.lt_of_mem hx
      constructor
      · intro h
        have hyb := (MarkedTree.mem_labels_of_mem_edges h).2
        have hyn := hd.lt_of_mem hyb
        refine ⟨⟨x, hxn⟩, ⟨y, hyn⟩, rfl, rfl, (key _ _).2 (Or.inl ⟨b, h⟩), ?_, ?_⟩
        · rw [hret]; rintro ⟨i, hi⟩; exact hd.red_not_mem i b (hi ▸ hx)
        · rw [hret]; rintro ⟨i, hi⟩; exact hd.red_not_mem i b (hi ▸ hyb)
      · rintro ⟨a, c, rfl, rfl, h, -, hc⟩
        rw [hret] at hc
        exact (hd.adj_iff_edges hx (fun i hi => hc ⟨i, hi⟩)).1 ((key a c).1 h)
    · intro x hx m
      cases m with
      | attach i =>
        constructor
        · intro h
          refine ⟨tpar G e' f' i, ?_, rfl⟩
          rw [htpar, hd.attachVertex_eq h]
        · rintro ⟨a, rfl, ha⟩
          obtain ⟨b', hb'⟩ := hd.attachVertex_spec i
          have hav : a.1 = d.attachVertex i := by rw [show a = tpar G e' f' i from ha, htpar]
          rw [hav] at hx ⊢
          rwa [hd.eq_of_mem (MarkedTree.mem_labels_of_mem_markedVertices hb') hx] at hb'
      | green i =>
        obtain ⟨bg, xg, hg⟩ := hd.exists_mark (NetMark.green i)
        constructor
        · intro h
          exact ⟨ppar G e' f' i, hppar i b x h, rfl⟩
        · rintro ⟨a, rfl, ha⟩
          have hav : a.1 = xg := by rw [show a = ppar G e' f' i from ha, hppar i bg xg hg]
          rw [hav] at hx ⊢
          rwa [hd.eq_of_mem (MarkedTree.mem_labels_of_mem_markedVertices hg) hx] at hg
  have hblock : ∀ b, btree G e' f' r b = d.block b := fun b =>
    MarkedTree.Built.unique (C := CN G) (M := MN G e' f') (fun _ _ _ h h' => MN_fun hT h h')
      (btree_spec (e := e') (f := f') hT b).2 (hbuilt b)
      ((btree_spec (e := e') (f := f') hT b).1.trans (hroot b).symm)
  have hred' : (fun i => ((e' i).1 : ℕ)) = d.red := funext hred
  change Decorated.mk (btree G e' f' r) (fun i => ((e' i).1 : ℕ)) = d
  rw [funext hblock, hred']

end Construction

/-- For a tree-child network, the tuples reassembling to it correspond to the indexings of its
reticulations together with a choice of tree parents. -/
private noncomputable def fiberEquiv {k n : ℕ} {G : Digraph (Fin n)} {r : Fin n}
    (hT : IsTreeChild G r) :
    {d : Decorated k // d.WF n ∧ d.digraph n = G ∧ d.rootLabel = r.1} ≃
      (Fin k ≃ {v : Fin n // IsReticulation G v}) ×
        (∀ v : {v : Fin n // IsReticulation G v}, {u : Fin n // G.Adj u v.1}) where
  toFun d := (Decorated.retEquivOf d.2.1 d.2.2.1, Decorated.parentOf d.2.1 d.2.2.1)
  invFun p := ⟨construct G p.1 p.2 r, construct_WF hT, construct_digraph hT,
    construct_rootLabel hT⟩
  left_inv d := Subtype.ext (construct_dataOf hT d.2.1 d.2.2.1 d.2.2.2)
  right_inv _ := Prod.ext (retEquivOf_construct hT) (parentOf_construct hT)

private theorem card_data {k n : ℕ} (G : Digraph (Fin n)) (hk : reticulationCount G = k) :
    Nat.card ((Fin k ≃ {v : Fin n // IsReticulation G v}) ×
      (∀ v : {v : Fin n // IsReticulation G v}, {u : Fin n // G.Adj u v.1})) =
        2 ^ k * k.factorial := by
  classical
  have e₀ : {v : Fin n // IsReticulation G v} ≃ Fin k :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact hk)
  rw [Nat.card_prod, mul_comm (2 ^ k)]
  congr 1
  · rw [Nat.card_congr (Equiv.equivCongr (Equiv.refl (Fin k)) e₀)]
    exact (Nat.card_perm (α := Fin k)).trans (by rw [Nat.card_fin])
  · rw [Nat.card_pi]
    have h2 : ∀ v : {v : Fin n // IsReticulation G v}, Nat.card {u : Fin n // G.Adj u v.1} = 2 :=
      fun v => v.2
    simp only [h2, Finset.prod_const, Finset.card_univ]
    rw [← Nat.card_eq_fintype_card]
    exact congrArg _ hk

/-- Splitting the normal tuples by their network. -/
private noncomputable def sigmaEquiv (k n : ℕ) :
    {d : Decorated k // d.WF n ∧ ∃ r : Fin n, r.1 = d.rootLabel ∧ IsNormal (d.digraph n) r} ≃
      Σ p : {p : Digraph (Fin n) × Fin n // IsNormal p.1 p.2 ∧ reticulationCount p.1 = k},
        {d : Decorated k // d.WF n ∧ d.digraph n = p.1.1 ∧ d.rootLabel = p.1.2.1} where
  toFun d := ⟨⟨(d.1.digraph n, d.2.2.choose), d.2.2.choose_spec.2,
    (Nat.card_congr (Decorated.retEquiv d.2.1).symm).trans (Nat.card_fin k)⟩,
    ⟨d.1, d.2.1, rfl, d.2.2.choose_spec.1.symm⟩⟩
  invFun q := ⟨q.2.1, q.2.2.1, q.1.1.2, q.2.2.2.2.symm, by rw [q.2.2.2.1]; exact q.1.2.1⟩
  left_inv d := rfl
  right_inv q := by
    obtain ⟨⟨⟨G, r⟩, hp⟩, ⟨d, hd, hG, hr⟩⟩ := q
    refine Sigma.subtype_ext (Subtype.ext (Prod.ext hG (Fin.ext ?_))) rfl
    exact ((Exists.choose_spec (p := fun r : Fin n => r.1 = d.rootLabel ∧
      IsNormal (d.digraph n) r) _).1).trans hr

-- Normal networks with an indexing of their reticulations and a choice of tree parents
-- correspond to well-formed decorated tuples whose network is normal.
theorem card_decorated_normal (k n : ℕ) :
    vertexLabelledNormalCount k n * (2 ^ k * k.factorial) =
      Nat.card {d : Decorated k //
        d.WF n ∧ ∃ r : Fin n, r.1 = d.rootLabel ∧ IsNormal (d.digraph n) r} := by
  classical
  rw [Nat.card_congr ((sigmaEquiv k n).trans
    (Equiv.sigmaCongrRight fun p => fiberEquiv p.2.1.1)), Nat.card_sigma]
  rw [Finset.sum_congr rfl fun p _ => card_data p.1.1 p.2.2, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, vertexLabelledNormalCount, Nat.card_eq_fintype_card]

end Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
