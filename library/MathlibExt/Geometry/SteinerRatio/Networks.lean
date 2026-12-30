/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SteinerRatio.Moves
public import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Tactic.Linarith

/-!
# Networks of planar links

Connectivity on a prescribed set can be tested by cuts. A list of links may have
repetitions, loops or extra vertices. For a nonempty terminal set, a connected list
using only terminals gives a simple spanning tree of no greater length.
-/

@[expose] public section

namespace MathlibExt.Geometry.SteinerRatio

/-- A list of planar links, allowing loops and repetitions. -/
abbrev Links := List (Plane × Plane)

/-- The predicate takes equal truth values across every link. -/
def Stable (es : Links) (P : Plane → Prop) : Prop :=
  ∀ e ∈ es, P e.1 ↔ P e.2

/-- Every cut separating two terminals crosses a link. -/
def Spans (es : Links) (V : Finset Plane) : Prop :=
  ∀ P : Plane → Prop, Stable es P → ∀ x ∈ V, ∀ y ∈ V, P x ↔ P y

/-- Both endpoints of every link belong to the indicated set. -/
def Internal (es : Links) (V : Finset Plane) : Prop :=
  ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V

/-- A terminal network with discounted cost at most the specified budget. -/
def Paid (V : Finset Plane) (b : ℝ) : Prop :=
  ∃ es : Links, Spans es V ∧ Internal es V ∧ 206 * linkCost es ≤ 250 * b

variable {es fs : Links} {P : Plane → Prop} {V : Finset Plane} {a b : Plane}

/-- An empty link list has zero total length. -/
@[simp] theorem linkCost_nil : linkCost [] = 0 := rfl

/-- Prepending a link from `x` to `y` adds their Euclidean distance to the total length. -/
@[simp] theorem linkCost_cons (x y : Plane) (s : Links) :
    linkCost ((x, y) :: s) = ‖x - y‖ + linkCost s := by simp [linkCost]

/-- The length of two concatenated link lists is the sum of their total lengths. -/
@[simp] theorem linkCost_append (s t : Links) : linkCost (s ++ t) = linkCost s + linkCost t := by
  simp [linkCost]

/-- The sum of the Euclidean lengths of a list of links is nonnegative. -/
theorem linkCost_nonneg (s : Links) : 0 ≤ linkCost s := by
  induction s with
  | nil => exact le_rfl
  | cons e s ih => exact add_nonneg (norm_nonneg _) ih

/-- A predicate is stable on a nonempty link list exactly when it agrees at the ends of
the first link and is stable on the remaining links. -/
@[simp] theorem stable_cons : Stable ((a, b) :: es) P ↔ (P a ↔ P b) ∧ Stable es P := by
  simp [Stable]

/-- A predicate is stable on two concatenated link lists exactly when it is stable on each. -/
@[simp] theorem stable_append : Stable (es ++ fs) P ↔ Stable es P ∧ Stable fs P := by
  simp [Stable, or_imp, forall_and]

/-- All endpoints in a concatenation belong to `V` exactly when all endpoints in each
of the two link lists belong to `V`. -/
@[simp] theorem internal_append : Internal (es ++ fs) V ↔ Internal es V ∧ Internal fs V := by
  simp [Internal, or_imp, forall_and]
  tauto

/-- If `V` admits a spanning network using only terminals with discounted cost at most `s`,
it admits one at any budget `t ≥ s`. -/
theorem Paid.mono {s t : ℝ} (h : Paid V s) (hst : s ≤ t) : Paid V t := by
  obtain ⟨es, hs, hi, hc⟩ := h
  exact ⟨es, hs, hi, by linarith⟩

private theorem grow_from (V : Finset Plane) (C : Finset Plane → ℝ → Prop)
    (step : ∀ s t x y, x ∈ s → y ∉ s → C s t → C (insert y s) (t + ‖x - y‖))
    (n : ℕ) (es : Links) (hn : es.length ≤ n) (s : Finset Plane) (t : ℝ) (h : C s t)
    (reach : ∀ P : Plane → Prop, Stable es P → (∀ x ∈ s, P x) → ∀ y ∈ V, P y) :
    ∃ s' t', V ⊆ s' ∧ C s' t' ∧ t' ≤ t + linkCost es := by
  classical
  induction n generalizing es s t with
  | zero =>
    have hnil : es = [] := by simpa using hn
    subst es
    exact ⟨s, t, fun y hy => reach (· ∈ s) (by simp [Stable]) (fun _ hx => hx) y hy, h,
      by simp⟩
  | succ n ih =>
    by_cases hs : Stable es (· ∈ s)
    · exact ⟨s, t, fun y hy => reach _ hs (fun _ hx => hx) y hy, h,
        le_add_of_nonneg_right (linkCost_nonneg _)⟩
    simp only [Stable, not_forall] at hs
    obtain ⟨⟨x, y⟩, he, hxy⟩ := hs
    obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp he
    have hn' : (l ++ r).length ≤ n := by simp at hn ⊢; omega
    have ext (s' : Finset Plane) (sub : s ⊆ s') (hx : x ∈ s') (hy : y ∈ s')
        (hc : C s' (t + ‖x - y‖)) :
        ∃ s'' t', V ⊆ s'' ∧ C s'' t' ∧ t' ≤ t + linkCost (l ++ (x, y) :: r) := by
      have hreach : ∀ Q : Plane → Prop, Stable (l ++ r) Q →
          (∀ z ∈ s', Q z) → ∀ v ∈ V, Q v := by
        intro Q he hp
        rw [stable_append] at he
        exact reach Q (stable_append.mpr ⟨he.1, stable_cons.mpr
          ⟨iff_of_true (hp x hx) (hp y hy), he.2⟩⟩) (fun z hz => hp z (sub hz))
      obtain ⟨s'', t', hv, ht, hb⟩ := ih _ hn' _ _ hc hreach
      exact ⟨s'', t', hv, ht, by simp at hb ⊢; linarith⟩
    change ¬ (x ∈ s ↔ y ∈ s) at hxy
    by_cases hx : x ∈ s
    · have hy : y ∉ s := fun hy => hxy (iff_of_true hx hy)
      exact ext (insert y s) (Finset.subset_insert ..) (by simp [hx]) (by simp)
        (step s t x y hx hy h)
    · have hy : y ∈ s := by by_contra hy; exact hxy (iff_of_false hx hy)
      exact ext (insert x s) (Finset.subset_insert ..) (by simp) (by simp [hy])
        (by rw [norm_sub_rev]; exact step s t y x hy hx h)

/-- Suppose `es` spans `V`, `a ∈ V`, and `C {a} 0` holds. If adding any fresh vertex
`y` to a set `s` by a link from `x ∈ s` preserves `C` when the cost increases by `‖x - y‖`,
then some `s ⊇ V` and `t ≤ linkCost es` satisfy `C s t`. -/
theorem Spans.grow (h : Spans es V) (ha : a ∈ V) (C : Finset Plane → ℝ → Prop)
    (base : C {a} 0)
    (step : ∀ s t x y, x ∈ s → y ∉ s → C s t → C (insert y s) (t + ‖x - y‖)) :
    ∃ s t, V ⊆ s ∧ C s t ∧ t ≤ linkCost es := by
  simpa only [zero_add] using grow_from V C step _ es le_rfl _ _ base
    (fun Q he hp y hy => (h Q he a ha y hy).mp (hp a (by simp)))

private theorem Spans.distance (h : Spans es V) (ha : a ∈ V) (hb : b ∈ V) :
    ‖a - b‖ ≤ linkCost es := by
  have step : ∀ s : Finset Plane, ∀ t : ℝ, ∀ x y : Plane, x ∈ s → y ∉ s →
      (∀ z ∈ s, ‖a - z‖ ≤ t) → ∀ z ∈ insert y s, ‖a - z‖ ≤ t + ‖x - y‖ := by
    intro s t x y hx _ hs z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact (norm_sub_le_norm_sub_add_norm_sub a x z).trans (by gcongr; exact hs x hx)
    · exact (hs z hz).trans (le_add_of_nonneg_right (norm_nonneg _))
  obtain ⟨s, t, hv, ht, hc⟩ := h.grow ha (fun s t => ∀ z ∈ s, ‖a - z‖ ≤ t) (by simp) step
  exact (ht b (hv hb)).trans hc

/-- A tree in the frozen graph model gives a spanning list of the same length. -/
theorem links_of_tree {G : SimpleGraph V} (hg : G.IsTree) :
    ∃ s : Links, Spans s V ∧ linkCost s = totalLength G := by
  classical
  have pair (e : Sym2 V) : ∃ p : V × V, e = s(p.1, p.2) := by
    induction e using Sym2.inductionOn with
    | _ x y => exact ⟨(x, y), rfl⟩
  choose p hp using pair
  let f := fun e : Sym2 V => ((p e).1.val, (p e).2.val)
  refine ⟨G.edgeFinset.toList.map f, ?_, ?_⟩
  · intro Q hQ x hx y hy
    have hadj (i j : V) (he : G.Adj i j) : Q i ↔ Q j := by
      have hm : s(i, j) ∈ G.edgeFinset.toList :=
        Finset.mem_toList.mpr (SimpleGraph.mem_edgeFinset.mpr he)
      have h := hQ _ (List.mem_map_of_mem (f := f) hm)
      change Q ((p s(i, j)).1 : Plane) ↔ Q ((p s(i, j)).2 : Plane) at h
      rcases Sym2.eq_iff.mp (hp s(i, j)) with e | e
      · rw [← e.1, ← e.2] at h
        exact h
      · rw [← e.1, ← e.2] at h
        exact h.symm
    have equiv : Equivalence (fun i j : V => Q i ↔ Q j) :=
      ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩
    exact Relation.reflTransGen_le_of_equivalence_of_le equiv hadj ⟨x, hx⟩ ⟨y, hy⟩
      ((SimpleGraph.reachable_iff_reflTransGen ..).mp (hg.connected _ _))
  · let g := fun e : Sym2 V => edgeLength (e.map Subtype.val)
    have hcost (e : Sym2 V) : ‖(f e).1 - (f e).2‖ = g e := by
      unfold g
      conv_rhs => rw [hp e]
      exact (dist_eq_norm ..).symm
    have hl := List.sum_toFinset g G.edgeFinset.nodup_toList
    rw [Finset.toList_toFinset] at hl
    simp only [linkCost, List.map_map, Function.comp_def, hcost]
    exact hl.symm

/-- A spanning list using only vertices of a nonempty finite set bounds the minimum
spanning tree length. Loops and repeated unordered edges are allowed. -/
theorem mst_le_links (hv : V.Nonempty) (hc : Spans es V) (hi : Internal es V) :
    mstLength V ≤ linkCost es := by
  classical
  let pair (e : {e // e ∈ es}) : Sym2 V :=
    s(⟨e.val.1, (hi e e.property).1⟩, ⟨e.val.2, (hi e e.property).2⟩)
  let l := es.attach.map pair
  let G := SimpleGraph.fromEdgeSet (l.toFinset : Set (Sym2 V))
  have hG : G.Connected := by
    have := hv.to_subtype
    constructor
    intro x y
    let Q := fun z : Plane => ∃ hz : z ∈ V, G.Reachable x ⟨z, hz⟩
    have he : Stable es Q := by
      intro e h
      let i : V := ⟨e.1, (hi e h).1⟩
      let j : V := ⟨e.2, (hi e h).2⟩
      have hreach : G.Reachable i j := by
        by_cases hn : i = j
        · rw [hn]
        have hm : s(i, j) ∈ l := List.mem_map.mpr ⟨⟨e, h⟩, List.mem_attach .., rfl⟩
        exact ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨List.mem_toFinset.mpr hm, hn⟩).reachable
      exact ⟨fun ⟨_, h₁⟩ => ⟨j.property, h₁.trans hreach⟩,
        fun ⟨_, h₂⟩ => ⟨i.property, h₂.trans hreach.symm⟩⟩
    obtain ⟨_, hy⟩ := (hc Q he x x.property y y.property).mp
      ⟨x.property, SimpleGraph.Reachable.refl x⟩
    exact hy
  obtain ⟨T, hle, ht⟩ := hG.exists_isTree_le
  apply (csInf_le ((steinerTreeLengths_bddBelow V).mono
    (spanningTreeLengths_subset_steinerTreeLengths V)) (show totalLength T ∈
      spanningTreeLengths V from ⟨T, ht, rfl⟩)).trans
  have hsub : T.edgeFinset ⊆ l.toFinset := by
    intro e
    induction e using Sym2.inductionOn with
    | _ i j =>
      intro h
      exact ((SimpleGraph.fromEdgeSet_adj _).mp (hle (SimpleGraph.mem_edgeFinset.mp h))).1
  let g := fun e : Sym2 V => edgeLength (e.map Subtype.val)
  calc
    totalLength T ≤ ∑ e ∈ l.toFinset, g e :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => edgeLength_nonneg _
    _ = (l.dedup.map g).sum := by
      rw [← List.sum_toFinset g (List.nodup_dedup _), List.toFinset_dedup]
    _ ≤ (l.map g).sum := by
      apply (l.dedup_sublist.map g).sum_le_sum
      intro x hx
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
      exact edgeLength_nonneg _
    _ = linkCost es := by
      unfold l
      rw [List.map_map]
      change (es.attach.map fun i => dist i.val.1 i.val.2).sum = _
      rw [List.attach_map_val (f := fun e : Plane × Plane => dist e.1 e.2)]
      simp only [dist_eq_norm, linkCost]

/-- Two distinct vertices in a finite set force its minimum spanning tree length
to be positive. -/
theorem mst_pos (hv : 2 ≤ V.card) : 0 < mstLength V := by
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp hv
  apply (norm_pos_iff.mpr (sub_ne_zero.mpr hne)).trans_le
  apply le_csInf (spanningTreeLengths_nonempty ⟨x, hx⟩)
  rintro _ ⟨G, hg, rfl⟩
  obtain ⟨s, hs, hcost⟩ := links_of_tree hg
  exact (hs.distance hx hy).trans_eq hcost

/-- A contact on a link, including either endpoint. -/
def OnLinks (es : Links) (p : Plane) := ∃ e ∈ es, Wbtw ℝ e.1 p e.2

/-- Cutting a segment at z leaves every point q of the segment in one of the
two pieces, by `wbtw_or_wbtw_smul_vadd_of_nonneg` and `Wbtw.trans_left_right`. -/
private theorem between_split {x y z q : Plane} (hz : Wbtw ℝ x z y)
    (hq : Wbtw ℝ x q y) : Wbtw ℝ x q z ∨ Wbtw ℝ z q y := by
  have aux : Wbtw ℝ x q z ∨ Wbtw ℝ x z q := by
    obtain ⟨a, ha, rfl⟩ := hq
    obtain ⟨b, hb, rfl⟩ := hz
    rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply]
    exact wbtw_or_wbtw_smul_vadd_of_nonneg x (y -ᵥ x) ha.1 hb.1
  exact aux.imp_right hq.trans_left_right

private theorem refine_one {o p : Plane} (hp : OnLinks es p)
    (hc : ∀ Q, Stable es Q → ∀ e ∈ es, Q e.1 ↔ Q o) :
    ∃ fs, linkCost fs = linkCost es ∧ (∀ q, OnLinks es q → OnLinks fs q) ∧
      (∀ Q, Stable fs Q → ∀ e ∈ fs, Q e.1 ↔ Q o) ∧
      ∀ Q, Stable fs Q → Stable es Q ∧ (Q p ↔ Q o) := by
  obtain ⟨⟨x, y⟩, hm, hz⟩ := hp
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp hm
  let fs := l ++ (x, p) :: (p, y) :: r
  have pull (Q : Plane → Prop) (h : Stable fs Q) : Stable (l ++ (x, y) :: r) Q ∧ (Q p ↔ Q o) := by
    simp only [fs, stable_append, stable_cons] at h
    have he := stable_append.mpr ⟨h.1, stable_cons.mpr ⟨h.2.1.trans h.2.2.1, h.2.2.2⟩⟩
    exact ⟨he, h.2.1.symm.trans (hc Q he (x, y) (by simp))⟩
  refine ⟨fs, ?_, ?_, ?_, pull⟩
  · have hd := hz.dist_add_dist
    simp only [dist_eq_norm] at hd
    simp only [fs, linkCost_append, linkCost_cons]
    linarith
  · rintro q ⟨e, he, hq⟩
    simp only [List.mem_append, List.mem_cons] at he
    rcases he with h | rfl | h
    · exact ⟨_, List.mem_append_left _ h, hq⟩
    · rcases between_split hz hq with h | h
      · exact ⟨(x, p), by simp [fs], h⟩
      · exact ⟨(p, y), by simp [fs], h⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)), hq⟩
  · intro Q hQ e he
    obtain ⟨h, hpo⟩ := pull Q hQ
    simp only [fs, List.mem_append, List.mem_cons] at he
    rcases he with h' | rfl | rfl | h'
    · exact hc Q h _ (List.mem_append_left _ h')
    · exact hc Q h (x, y) (by simp)
    · exact hpo
    · exact hc Q h _ (List.mem_append_right _ (List.mem_cons_of_mem _ h'))

/-- If all links are in the component of o and the given points lie on links,
subdivide to connect all these points to o while preserving length and every
original endpoint connection tested by cuts. -/
theorem refine_links {o : Plane} (xs : List Plane) (hp : ∀ p ∈ xs, OnLinks es p)
    (hc : ∀ Q, Stable es Q → ∀ e ∈ es, Q e.1 ↔ Q o) :
    ∃ fs, linkCost fs = linkCost es ∧
      ∀ Q, Stable fs Q → Stable es Q ∧ ∀ p ∈ xs, Q p ↔ Q o := by
  induction xs generalizing es with
  | nil => exact ⟨es, rfl, fun Q h => ⟨h, by simp⟩⟩
  | cons p xs ih =>
    obtain ⟨fs, he, hq, h, pull⟩ := refine_one (hp p List.mem_cons_self) hc
    obtain ⟨gs, hg, hb⟩ := ih (fun q h' => hq _ (hp q (List.mem_cons_of_mem _ h'))) h
    refine ⟨gs, hg.trans he, fun Q hQ => ?_⟩
    obtain ⟨hs, hr⟩ := hb Q hQ
    exact ⟨(pull Q hs).1, List.forall_mem_cons.mpr ⟨(pull Q hs).2, hr⟩⟩

end MathlibExt.Geometry.SteinerRatio
