/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Karp.Color
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.IntervalNumberAtMostKDefs
public import CSLibExt.Complexity.NPComplete.MaxCutDefs
public import CSLibExt.Complexity.NPComplete.SimpleMaxCutTwoIntervalDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.SimpleMaxCutDegreeThreeHardness
import CSLibExt.Complexity.NPComplete.TwoSubdivisionDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to SIMPLE MAX CUT on 2-interval graphs

The theorem `satDec_polyManyOneRed_simpleMaxCutTwoInterval` composes the reduction to
SIMPLE MAX CUT on graphs of maximum degree three with a subdivision of every edge into
a path of length three. For fixed sides of the original vertices, the best cut on each path has
two crossing edges plus one if its endpoints lie on opposite sides.

The original vertices receive pairwise disjoint intervals. Each new vertex receives a
point in its original neighbor's interval and a point shared with the other new vertex
on the same path. The reduction checks the source conditions before subdividing and
sends malformed inputs to a fixed no-instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTwoInterval

open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible)
open MetaMathlibExt.Complexity.NPComplete.IntervalNumberAtMostK (IsMultipleIntervalGraph)

open Cslib.Complexity.Karp (edgeGraph)
open MinimumCutLinearArrangementTwoSubdivisionPlanar (twoSubdivisionEdges)

private abbrev Edge := ℕ × ℕ

private def pathEdges (n : ℕ) (e : Edge) (j : ℕ) : List Edge :=
  [(e.1, n + 2 * j), (n + 2 * j, n + 2 * j + 1), (n + 2 * j + 1, e.2)]

private theorem edges_eq (n : ℕ) (es : List Edge) :
    twoSubdivisionEdges n es = es.zipIdx.flatMap (fun p => pathEdges n p.1 p.2) := rfl

private theorem zipIdx_getElem {α : Type} {es : List α} {e : α} {j : ℕ} :
    (e, j) ∈ es.zipIdx ↔ ∃ h : j < es.length, es[j] = e := by
  simp [List.mem_iff_getElem, List.getElem_zipIdx]

private theorem mem_edges {n : ℕ} {es : List Edge} {e : Edge} :
    e ∈ twoSubdivisionEdges n es ↔ ∃ j : Fin es.length, e ∈ pathEdges n es[j] j := by
  rw [edges_eq, List.mem_flatMap]
  constructor
  · rintro ⟨⟨a, j⟩, hj, he⟩
    obtain ⟨hlt, rfl⟩ := zipIdx_getElem.mp hj
    exact ⟨⟨j, hlt⟩, he⟩
  · rintro ⟨j, hj⟩
    exact ⟨(es[j], j), zipIdx_getElem.mpr ⟨j.isLt, rfl⟩, hj⟩

private theorem length_edges (n : ℕ) (es : List Edge) :
    (twoSubdivisionEdges n es).length = 3 * es.length := by
  rw [edges_eq]
  suffices ∀ l : List (Edge × ℕ), (l.flatMap (fun p => pathEdges n p.1 p.2)).length =
      3 * l.length by simpa using this es.zipIdx
  intro l
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    change 3 + 3 * l.length = _
    omega

private def subdivide (i : MaxCutInstance) : MaxCutInstance :=
  (i.1 + 2 * i.2.1.length, twoSubdivisionEdges i.1 i.2.1, i.2.2 + 2 * i.2.1.length)

private def EndpointsIn (n : ℕ) (es : List Edge) : Prop :=
  ∀ e ∈ es, e.1 < n ∧ e.2 < n

private theorem get_bounds {n : ℕ} {es : List Edge} (h : EndpointsIn n es)
    (j : Fin es.length) : (es[j]).1 < n ∧ (es[j]).2 < n :=
  h _ (List.getElem_mem j.isLt)

private theorem subdivide_simple {n k : ℕ} {es : List Edge} (h : EndpointsIn n es) :
    MaxCut.WellFormed (subdivide (n, es, k)) := by
  constructor
  · change (twoSubdivisionEdges n es).Nodup
    rw [edges_eq, List.nodup_flatMap]
    constructor
    · intro p hp
      obtain ⟨a, j⟩ := p
      obtain ⟨hj, rfl⟩ := zipIdx_getElem.mp hp
      have hleft : (es[j]).1 < n + 2 * j :=
        lt_of_lt_of_le (h _ (List.getElem_mem hj)).1 (Nat.le_add_right _ _)
      have hright : (es[j]).1 < n + 2 * j + 1 := Nat.lt_succ_of_lt hleft
      simp [pathEdges, hleft.ne, hright.ne]
    · rw [List.pairwise_iff_getElem]
      intro j l hj hl hjl
      have hj' : j < es.length := by simpa using hj
      have hl' : l < es.length := by simpa using hl
      simp only [List.getElem_zipIdx, Nat.zero_add]
      apply List.disjoint_left.mpr
      intro e hep heq
      have hb := h es[j] (List.getElem_mem hj')
      have hc := h es[l] (List.getElem_mem hl')
      rcases e with ⟨u, v⟩
      simp only [pathEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hep heq
      omega
  · change ∀ e ∈ twoSubdivisionEdges n es, e.1 < n + 2 * es.length ∧
      e.2 < n + 2 * es.length ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ twoSubdivisionEdges n es
    intro e he
    obtain ⟨j, hj⟩ := mem_edges.mp he
    have hb := get_bounds h j
    have hjlt := j.isLt
    rcases e with ⟨u, v⟩
    change u < n + 2 * es.length ∧ v < n + 2 * es.length ∧ u ≠ v ∧
      (v, u) ∉ twoSubdivisionEdges n es
    simp only [pathEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hj
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro hr
    obtain ⟨k, hk⟩ := mem_edges.mp hr
    have hc := get_bounds h k
    simp only [pathEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
    omega

private def cutCount (c : ℕ → Bool) (es : List Edge) : ℕ :=
  (es.filter fun e => c e.1 != c e.2).length

private theorem feasible_iff_count {n k : ℕ} {es : List Edge} (h : EndpointsIn n es) :
    MaxCutFeasible (n, es, k) ↔ ∃ c : ℕ → Bool, k ≤ cutCount c es := by
  classical
  constructor
  · rintro ⟨S, -, C, hC, hk, hcross⟩
    let c : ℕ → Bool := fun v => decide (v ∈ S)
    have hc : C.filter (fun e => c e.1 != c e.2) = C := by
      apply List.filter_eq_self.mpr
      intro e he
      rcases hcross e he with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [c, ha, hb]
    refine ⟨c, hk.trans ?_⟩
    simpa only [cutCount, hc] using (hC.filter (fun e => c e.1 != c e.2)).length_le
  · rintro ⟨c, hk⟩
    let S := (Finset.range n).filter fun v => c v = true
    let C := es.filter fun e => c e.1 != c e.2
    refine ⟨S, fun v hv => Finset.mem_range.mp (Finset.mem_filter.mp hv).1,
      C, List.filter_sublist, hk, ?_⟩
    intro e he
    obtain ⟨hem, hcross⟩ := List.mem_filter.mp he
    obtain ⟨ha, hb⟩ := h e hem
    cases hc₁ : c e.1 <;> cases hc₂ : c e.2 <;> simp_all [S]

private theorem cutCount_append (c : ℕ → Bool) (es fs : List Edge) :
    cutCount c (es ++ fs) = cutCount c es + cutCount c fs := by
  simp [cutCount, List.filter_append]

private theorem path_bound (c : ℕ → Bool) (n j : ℕ) (e : Edge) :
    cutCount c (pathEdges n e j) ≤ 2 + cutCount c [e] := by
  cases ha : c e.1 <;> cases hb : c e.2 <;>
    cases hl : c (n + 2 * j) <;> cases hr : c (n + 2 * j + 1) <;>
    simp [cutCount, pathEdges, ha, hb, hl, hr]

private theorem path_sum_le (n : ℕ) (es : List Edge) (c : ℕ → Bool) :
    cutCount c (twoSubdivisionEdges n es) ≤ 2 * es.length + cutCount c es := by
  rw [edges_eq]
  suffices ∀ j, cutCount c ((es.zipIdx j).flatMap (fun p => pathEdges n p.1 p.2)) ≤
      2 * es.length + cutCount c es from this 0
  induction es with
  | nil => simp [cutCount]
  | cons e es ih =>
    intro j
    have h₁ := path_bound c n j e
    have h₂ := ih (j + 1)
    have hd := cutCount_append c [e] es
    simp only [List.zipIdx_cons, List.flatMap_cons, cutCount_append, List.length_cons]
    change cutCount c (e :: es) = _ at hd
    omega

private def extendedSide (n : ℕ) (es : List Edge) (c : ℕ → Bool) (v : ℕ) : Bool :=
  if v < n then c v
  else
    let e := es.getD ((v - n) / 2) (0, 0)
    if (v - n) % 2 = 0 then !c e.1 else !c e.2

private theorem extended_path {n : ℕ} {es : List Edge} (h : EndpointsIn n es)
    (c : ℕ → Bool) (j : Fin es.length) :
    cutCount (extendedSide n es c) (pathEdges n es[j] j) = 2 + cutCount c [es[j]] := by
  obtain ⟨ha, hb⟩ := get_bounds h j
  let x := n + 2 * (j : ℕ)
  have h₁ : extendedSide n es c (es[j]).1 = c (es[j]).1 := ite_eq_left ha
  have h₂ : extendedSide n es c (es[j]).2 = c (es[j]).2 := ite_eq_left hb
  have hl : extendedSide n es c x = !c (es[j]).1 := by
    simp [extendedSide, show ¬ x < n by dsimp [x]; omega,
      show (x - n) / 2 = (j : ℕ) by dsimp [x]; omega,
      show (x - n) % 2 = 0 by dsimp [x]; omega]
  have hr : extendedSide n es c (x + 1) = !c (es[j]).2 := by
    simp [extendedSide, show ¬ x + 1 < n by dsimp [x]; omega,
      show (x + 1 - n) / 2 = (j : ℕ) by dsimp [x]; omega,
      show (x + 1 - n) % 2 = 1 by dsimp [x]; omega]
  change cutCount (extendedSide n es c) [((es[j]).1, x), (x, x + 1), (x + 1, (es[j]).2)] = _
  simp only [cutCount, List.filter_cons, List.filter_nil]
  rw [h₁, h₂, hl, hr]
  cases c (es[j]).1 <;> cases c (es[j]).2 <;> rfl

private theorem cutCount_flatMap {α : Type} (c : ℕ → Bool) (f : α → List Edge) (l : List α) :
    cutCount c (l.flatMap f) = (l.map fun a => cutCount c (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [cutCount_append, ih]

private theorem extended_count {n : ℕ} {es : List Edge} (h : EndpointsIn n es) (c : ℕ → Bool) :
    cutCount (extendedSide n es c) (twoSubdivisionEdges n es) =
      2 * es.length + cutCount c es := by
  rw [edges_eq, cutCount_flatMap]
  have hmap : es.zipIdx.map (fun p => cutCount (extendedSide n es c) (pathEdges n p.1 p.2)) =
      es.zipIdx.map (fun p => 2 + cutCount c [p.1]) := by
    apply List.map_congr_left
    intro p hp
    obtain ⟨e, j⟩ := p
    obtain ⟨hj, rfl⟩ := zipIdx_getElem.mp hp
    exact extended_path h c ⟨j, hj⟩
  rw [hmap]
  change (es.zipIdx.map ((fun e => 2 + cutCount c [e]) ∘ Prod.fst)).sum = _
  rw [← List.map_map, List.zipIdx_map_fst]
  suffices key : ∀ l : List Edge, (l.map fun e => 2 + cutCount c [e]).sum =
      2 * l.length + cutCount c l from key es
  intro l
  induction l with
  | nil => rfl
  | cons e l ih =>
    have hd := cutCount_append c [e] l
    change cutCount c (e :: l) = _ at hd
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem subdivide_feasible {n k : ℕ} {es : List Edge} (h : EndpointsIn n es) :
    MaxCutFeasible (subdivide (n, es, k)) ↔ MaxCutFeasible (n, es, k) := by
  have hs := (subdivide_simple (k := k) h).2
  have hb : EndpointsIn (n + 2 * es.length) (twoSubdivisionEdges n es) :=
    fun e he => ⟨(hs e he).1, (hs e he).2.1⟩
  change MaxCutFeasible (n + 2 * es.length, twoSubdivisionEdges n es, k + 2 * es.length) ↔ _
  rw [feasible_iff_count hb, feasible_iff_count h]
  constructor
  · rintro ⟨c, hc⟩
    have := path_sum_le n es c
    exact ⟨c, by omega⟩
  · rintro ⟨c, hc⟩
    exact ⟨extendedSide n es c, by rw [extended_count h]; omega⟩

private abbrev Vertex (n m : ℕ) := Fin n ⊕ (Fin m × Bool)

private def vertexCode {n m : ℕ} : Vertex n m → Fin (n + 2 * m)
  | .inl v => ⟨v, by have := v.isLt; omega⟩
  | .inr (j, b) => ⟨n + 2 * j + b.toNat, by have := j.isLt; cases b <;> simp; omega⟩

private theorem vertexCode_bijective (n m : ℕ) :
    Function.Bijective (vertexCode : Vertex n m → Fin (n + 2 * m)) := by
  constructor
  · intro a b h
    have hval := congrArg Fin.val h
    rcases a with a | ⟨j, s⟩ <;> rcases b with b | ⟨k, t⟩
    · exact congrArg Sum.inl (Fin.ext hval)
    · have := a.isLt
      simp only [vertexCode] at hval
      omega
    · have := b.isLt
      simp only [vertexCode] at hval
      omega
    · cases s <;> cases t <;> simp [vertexCode] at hval ⊢ <;> omega
  · intro v
    have hv := v.isLt
    by_cases h : v.val < n
    · exact ⟨.inl ⟨v, h⟩, Fin.ext rfl⟩
    · let j : Fin m := ⟨(v.val - n) / 2, by omega⟩
      by_cases hb : (v.val - n) % 2 = 0
      · exact ⟨.inr (j, false), Fin.ext (by simp [vertexCode, j]; omega)⟩
      · exact ⟨.inr (j, true), Fin.ext (by simp [vertexCode, j]; omega)⟩

private def endpoint (es : List Edge) (j : Fin es.length) (side : Bool) : ℕ :=
  if side then (es[j]).2 else (es[j]).1

private theorem endpoint_lt {n : ℕ} {es : List Edge} (h : EndpointsIn n es)
    (j : Fin es.length) (b : Bool) : endpoint es j b < n := by
  obtain ⟨ha, hb⟩ := get_bounds h j
  cases b <;> simpa [endpoint]

private def linked {n : ℕ} (es : List Edge) : Vertex n es.length → Vertex n es.length → Prop
  | .inl _, .inl _ => False
  | .inl v, .inr (j, b) => v.val = endpoint es j b
  | .inr (j, b), .inl v => v.val = endpoint es j b
  | .inr (j, b), .inr (k, c) => j = k ∧ b ≠ c

private theorem linked_symm {n : ℕ} (es : List Edge) (a b : Vertex n es.length) :
    linked es a b ↔ linked es b a := by
  rcases a with a | ⟨j, s⟩ <;> rcases b with b | ⟨k, t⟩ <;>
    simp [linked, eq_comm]

private theorem mem_path_linked {n : ℕ} {es : List Edge} (h : EndpointsIn n es)
    (a b : Vertex n es.length) (j : Fin es.length)
    (he : ((vertexCode a).val, (vertexCode b).val) ∈ pathEdges n es[j] j) : linked es a b := by
  obtain ⟨h₁, h₂⟩ := get_bounds h j
  let u : Vertex n es.length := .inl ⟨(es[j]).1, h₁⟩
  let v : Vertex n es.length := .inl ⟨(es[j]).2, h₂⟩
  let l : Vertex n es.length := .inr (j, false)
  let r : Vertex n es.length := .inr (j, true)
  have identify (x y : Vertex n es.length) (heq : (vertexCode x).val = (vertexCode y).val) :
      x = y := (vertexCode_bijective n es.length).1 (Fin.ext heq)
  simp only [pathEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
  rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [identify a u ha, identify b l hb]
    exact Eq.refl _
  · rw [identify a l ha, identify b r hb]
    exact ⟨rfl, by decide⟩
  · rw [identify a r ha, identify b v hb]
    exact Eq.refl _

private theorem adj_iff_linked {n : ℕ} {es : List Edge} (h : EndpointsIn n es)
    (a b : Vertex n es.length) (hab : a ≠ b) :
    (edgeGraph (n + 2 * es.length) (twoSubdivisionEdges n es)).Adj (vertexCode a) (vertexCode b) ↔
      linked es a b := by
  rw [edgeGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, he | he⟩
    · obtain ⟨j, hj⟩ := mem_edges.mp he
      exact mem_path_linked h a b j hj
    · obtain ⟨j, hj⟩ := mem_edges.mp he
      exact (linked_symm es a b).mpr (mem_path_linked h b a j hj)
  · intro hl
    refine ⟨fun he => hab ((vertexCode_bijective n es.length).1 he), ?_⟩
    rcases a with a | ⟨j, s⟩ <;> rcases b with b | ⟨k, t⟩
    · exact hl.elim
    · change a.val = endpoint es k t at hl
      cases t <;> simp only [endpoint, Bool.false_eq_true, ↓reduceIte] at hl
      · exact Or.inl (mem_edges.mpr ⟨k, by simp [pathEdges, vertexCode, hl]⟩)
      · exact Or.inr (mem_edges.mpr ⟨k, by simp [pathEdges, vertexCode, hl]⟩)
    · change b.val = endpoint es j s at hl
      cases s <;> simp only [endpoint, Bool.false_eq_true, ↓reduceIte] at hl
      · exact Or.inr (mem_edges.mpr ⟨j, by simp [pathEdges, vertexCode, hl]⟩)
      · exact Or.inl (mem_edges.mpr ⟨j, by simp [pathEdges, vertexCode, hl]⟩)
    · obtain ⟨rfl, hst⟩ := hl
      cases s <;> cases t
      · exact (hst rfl).elim
      · exact Or.inl (mem_edges.mpr ⟨j, by simp [pathEdges, vertexCode]⟩)
      · exact Or.inr (mem_edges.mpr ⟨j, by simp [pathEdges, vertexCode]⟩)
      · exact (hst rfl).elim

private structure Window where
  region : ℕ
  low : ℕ
  high : ℕ

private def window {n : ℕ} (es : List Edge) :
    Vertex n es.length → Bool → Window
  | .inl v, _ => ⟨v, 0, 2 * es.length⟩
  | .inr (j, b), false =>
    ⟨endpoint es j b, 2 * j + b.toNat, 2 * j + b.toNat⟩
  | .inr (j, _), true => ⟨n, j, j⟩

private def Window.left (d : ℕ) (w : Window) : ℝ :=
  ((w.region * d + w.low : ℕ) : ℝ)

private def Window.right (d : ℕ) (w : Window) : ℝ :=
  ((w.region * d + w.high : ℕ) : ℝ)

private def Window.set (d : ℕ) (w : Window) : Set ℝ := Set.Icc (w.left d) (w.right d)

private theorem window_bounds {n : ℕ} (es : List Edge) (a : Vertex n es.length) (p : Bool) :
    (window es a p).low ≤ (window es a p).high ∧ (window es a p).high < 2 * es.length + 1 := by
  rcases a with a | ⟨j, b⟩
  · simp [window]
  · have := j.isLt
    cases p <;> cases b <;> simp [window] <;> omega

private theorem window_inter {d : ℕ} (a b : Window)
    (ha : a.low ≤ a.high ∧ a.high < d) (hb : b.low ≤ b.high ∧ b.high < d) :
    (a.set d ∩ b.set d).Nonempty ↔
      a.region = b.region ∧ a.low ≤ b.high ∧ b.low ≤ a.high := by
  have separate (u v p q : ℕ) (hp : p < d) (h : u < v) : u * d + p < v * d + q := by
    have hm := Nat.mul_le_mul_right d (show u + 1 ≤ v by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega
  constructor
  · rintro ⟨x, ⟨hax, hxa⟩, ⟨hbx, hxb⟩⟩
    change a.left d ≤ x at hax
    change x ≤ a.right d at hxa
    change b.left d ≤ x at hbx
    change x ≤ b.right d at hxb
    unfold Window.left at hax hbx
    unfold Window.right at hxa hxb
    have h₁ : a.region * d + a.low ≤ b.region * d + b.high :=
      Nat.cast_le.mp (hax.trans hxb)
    have h₂ : b.region * d + b.low ≤ a.region * d + a.high :=
      Nat.cast_le.mp (hbx.trans hxa)
    have hr : a.region = b.region := by
      rcases lt_trichotomy a.region b.region with hr | hr | hr
      · exact (not_lt_of_ge h₂ (separate _ _ _ _ ha.2 hr)).elim
      · exact hr
      · exact (not_lt_of_ge h₁ (separate _ _ _ _ hb.2 hr)).elim
    rw [hr] at h₁ h₂
    exact ⟨hr, by omega, by omega⟩
  · rintro ⟨hr, h₁, h₂⟩
    have hal : a.left d ≤ a.right d :=
      Nat.cast_le.mpr (Nat.add_le_add_left ha.1 (a.region * d))
    have hbl : b.left d ≤ b.right d :=
      Nat.cast_le.mpr (Nat.add_le_add_left hb.1 (b.region * d))
    have hab : a.left d ≤ b.right d := by
      unfold Window.left Window.right
      rw [hr]
      exact Nat.cast_le.mpr (Nat.add_le_add_left h₁ (b.region * d))
    have hba : b.left d ≤ a.right d := by
      unfold Window.left Window.right
      rw [hr]
      exact Nat.cast_le.mpr (Nat.add_le_add_left h₂ (b.region * d))
    exact ⟨max (a.left d) (b.left d),
      ⟨le_max_left _ _, max_le hal hba⟩, ⟨le_max_right _ _, max_le hab hbl⟩⟩

private theorem windows_linked {n : ℕ} {es : List Edge} (h : EndpointsIn n es)
    (a b : Vertex n es.length) (hab : a ≠ b) :
    (∃ p q : Bool,
      ((window es a p).set (2 * es.length + 1) ∩
        (window es b q).set (2 * es.length + 1)).Nonempty) ↔ linked es a b := by
  have meet (p q : Bool) := window_inter _ _ (window_bounds es a p) (window_bounds es b q)
  simp only [meet]
  rcases a with a | ⟨j, s⟩ <;> rcases b with b | ⟨k, t⟩
  · have hne : a ≠ b := fun he => hab (congrArg Sum.inl he)
    simp [window, linked, Fin.val_inj, hne]
  · have htk : 2 * (k : ℕ) + t.toNat ≤ 2 * es.length := by
      have := k.isLt
      cases t <;> simp
    constructor
    · rintro ⟨p, q, hq⟩
      cases q
      · exact hq.1
      · exact False.elim ((Nat.ne_of_lt a.isLt) hq.1)
    · intro he
      exact ⟨false, false, he, Nat.zero_le _, htk⟩
  · have hsj : 2 * (j : ℕ) + s.toNat ≤ 2 * es.length := by
      have := j.isLt
      cases s <;> simp
    constructor
    · rintro ⟨p, q, hp⟩
      cases p
      · exact hp.1.symm
      · exact False.elim ((Nat.ne_of_lt b.isLt) hp.1.symm)
    · intro he
      exact ⟨false, false, he.symm, hsj, Nat.zero_le _⟩
  · have hj := endpoint_lt h j s
    have hk := endpoint_lt h k t
    constructor
    · rintro ⟨p, q, hp⟩
      cases p <;> cases q
      · have he : 2 * (j : ℕ) + s.toNat = 2 * (k : ℕ) + t.toNat :=
          Nat.le_antisymm hp.2.1 hp.2.2
        have hjk : j = k := Fin.ext (by cases s <;> cases t <;> simp at he <;> omega)
        have hst : s = t := by
          subst k
          cases s <;> cases t <;> simp_all
        exact (hab (by subst k; subst t; rfl)).elim
      · exact (Nat.ne_of_lt hj hp.1).elim
      · exact (Nat.ne_of_lt hk hp.1.symm).elim
      · have he : j = k := Fin.ext (Nat.le_antisymm hp.2.1 hp.2.2)
        exact ⟨he, fun ht => hab (by subst k; subst t; rfl)⟩
    · rintro ⟨rfl, _⟩
      exact ⟨true, true, rfl, le_rfl, le_rfl⟩

private theorem subdivide_intervals {n : ℕ} {es : List Edge} (h : EndpointsIn n es) :
    IsMultipleIntervalGraph 2 (edgeGraph (n + 2 * es.length) (twoSubdivisionEdges n es)) := by
  classical
  let code := Equiv.ofBijective vertexCode (vertexCode_bijective n es.length)
  let bool (p : Fin 2) : Bool := decide (p.val = 1)
  let w (v : Fin (n + 2 * es.length)) (p : Fin 2) := window es (code.symm v) (bool p)
  let d := 2 * es.length + 1
  refine ⟨fun v j => (w v j).left d, fun v j => (w v j).right d, ?_, ?_⟩
  · intro v j
    have hb : (w v j).low ≤ (w v j).high := (window_bounds es (code.symm v) (bool j)).1
    exact Nat.cast_le.mpr (Nat.add_le_add_left hb ((w v j).region * d))
  · intro u v hne
    have hr : linked es (code.symm u) (code.symm v) ↔
        (edgeGraph (n + 2 * es.length) (twoSubdivisionEdges n es)).Adj u v := by
      have ha := adj_iff_linked h (code.symm u) (code.symm v)
        (fun he => hne (code.symm.injective he))
      change (edgeGraph _ _).Adj (code (code.symm u)) (code (code.symm v)) ↔ _ at ha
      simpa using ha.symm
    rw [← hr, ← windows_linked h _ _ (fun he => hne (code.symm.injective he))]
    constructor
    · rintro ⟨p, q, x, hp, hq⟩
      let idx (b : Bool) : Fin 2 := if b then 1 else 0
      have hidx (b : Bool) : bool (idx b) = b := by cases b <;> rfl
      refine ⟨x, Set.mem_iUnion.mpr ⟨idx p, ?_⟩, Set.mem_iUnion.mpr ⟨idx q, ?_⟩⟩
      · simpa only [Window.set, w, d, hidx] using hp
      · simpa only [Window.set, w, d, hidx] using hq
    · rintro ⟨x, hpu, hpv⟩
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hpu
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hpv
      exact ⟨bool p, bool q, x, hp, hq⟩

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open Cslib.Complexity.PolynomialEncoding

private def incident (es : List Edge) (v : ℕ) : List Edge :=
  es.filter fun e => decide (e.1 = v) || decide (e.2 = v)

open Classical in
private theorem length_incident {n k : ℕ} {es : List Edge}
    (hw : MaxCut.WellFormed (n, es, k)) (v : Fin n) :
    (incident es v).length = (edgeGraph n es).degree v := by
  let other (e : Edge) := if e.1 = v.val then e.2 else e.1
  let neighbors := (incident es v).map other
  have he_iff (b : ℕ) : b ∈ neighbors ↔ (v.val, b) ∈ es ∨ (b, v.val) ∈ es := by
    simp only [neighbors, List.mem_map, incident, List.mem_filter, Bool.or_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨a, c⟩, he, hother⟩
      change (a, c) ∈ es ∧ (a = v.val ∨ c = v.val) at he
      rcases he with ⟨he, h | h⟩
      · subst a
        have hc : c = b := by simpa [other] using hother
        exact Or.inl (hc ▸ he)
      · subst c
        have hne : a ≠ v.val := (hw.2 _ he).2.2.1
        have ha : a = b := by simpa [other, hne] using hother
        exact Or.inr (ha ▸ he)
    · rintro (he | he)
      · exact ⟨(v.val, b), ⟨he, Or.inl rfl⟩, by simp [other]⟩
      · have hne : b ≠ v.val := (hw.2 _ he).2.2.1
        exact ⟨(b, v.val), ⟨he, Or.inr rfl⟩, by simp [other, hne]⟩
  have nd : neighbors.Nodup := by
    apply List.Nodup.map_on _ (hw.1.filter _)
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
    simp only [List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at hab hcd
    obtain ⟨hab, ha | hb⟩ := hab
    · subst a
      obtain ⟨hcd, hc | hd⟩ := hcd
      · subst c
        simpa [other] using he
      · subst d
        have hc : c ≠ v.val := (hw.2 _ hcd).2.2.1
        have hb : b = c := by simpa [other, hc] using he
        subst c
        exact ((hw.2 _ hab).2.2.2 hcd).elim
    · subst b
      have ha : a ≠ v.val := (hw.2 _ hab).2.2.1
      obtain ⟨hcd, hc | hd⟩ := hcd
      · subst c
        have hd : a = d := by simpa [other, ha] using he
        subst d
        exact ((hw.2 _ hab).2.2.2 hcd).elim
      · subst d
        have hc : c ≠ v.val := (hw.2 _ hcd).2.2.1
        simpa [other, ha, hc] using he
  have hset : neighbors.toFinset = ((edgeGraph n es).neighborFinset v).map Fin.valEmbedding := by
    ext b
    rw [List.mem_toFinset, he_iff, Finset.mem_map]
    have mk (hb : b < n) (hne : v.val ≠ b)
        (he : (v.val, b) ∈ es ∨ (b, v.val) ∈ es) :
        ∃ w ∈ (edgeGraph n es).neighborFinset v, Fin.valEmbedding w = b :=
      ⟨⟨b, hb⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr
        ⟨fun h => hne (congrArg Fin.val h), he⟩, rfl⟩
    constructor
    · intro h
      rcases h with he | he
      · exact mk (hw.2 _ he).2.1 (hw.2 _ he).2.2.1 (Or.inl he)
      · exact mk (hw.2 _ he).1 (hw.2 _ he).2.2.1.symm (Or.inr he)
    · rintro ⟨w, hw', rfl⟩
      exact ((SimpleGraph.mem_neighborFinset _ _ _).mp hw').2
  calc
    (incident es v).length = neighbors.length := by simp [neighbors]
    _ = neighbors.toFinset.card := (List.toFinset_card_of_nodup nd).symm
    _ = (edgeGraph n es).degree v := by
      rw [hset, Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]

private def edgeCheck (i : MaxCutInstance) (e : Edge) : Bool :=
  decide (e.1 < i.1) && (decide (e.2 < i.1) &&
    (!decide (e.1 = e.2) && (decide (i.2.1.count e < 2) &&
    (decide (i.2.1.count (e.2, e.1) = 0) &&
    (decide ((incident i.2.1 e.1).length < 4) &&
      decide ((incident i.2.1 e.2).length < 4))))))

private def check (i : MaxCutInstance) : Bool :=
  decide (0 < i.2.2) && i.2.1.all (edgeCheck i)

private theorem check_iff (i : MaxCutInstance) :
    check i = true ↔ SimpleMaxCutDegreeThree.WellFormed i := by
  classical
  obtain ⟨n, es, k⟩ := i
  simp only [check, edgeCheck, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true]
  constructor
  · rintro ⟨hk, he⟩
    have hw : MaxCut.WellFormed (n, es, k) := by
      refine ⟨List.nodup_iff_count_le_one.mpr fun e => ?_, fun e hm => ?_⟩
      · by_cases hm : e ∈ es
        · exact Nat.le_of_lt_succ (he e hm).2.2.2.1
        · simp [List.count_eq_zero_of_not_mem hm]
      · obtain ⟨ha, hb, hn, -, hr, -, -⟩ := he e hm
        refine ⟨ha, hb, hn, ?_⟩
        exact List.count_eq_zero.mp hr
    refine ⟨hw, fun v => ?_, hk⟩
    rw [← length_incident hw v]
    by_cases hm : incident es v.val = []
    · simp [hm]
    · obtain ⟨e, he'⟩ := List.exists_mem_of_ne_nil _ hm
      obtain ⟨hmem, hv⟩ := List.mem_filter.mp he'
      obtain ⟨-, -, -, -, -, h₁, h₂⟩ := he e hmem
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hv
      rcases hv with hv | hv
      · rw [← hv]
        omega
      · rw [← hv]
        omega
  · rintro ⟨hw, hd, hk⟩
    refine ⟨hk, fun e he => ?_⟩
    obtain ⟨h₁, h₂, hne, hr⟩ := hw.2 e he
    refine ⟨h₁, h₂, hne, Nat.lt_succ_of_le (List.nodup_iff_count_le_one.mp hw.1 e),
      List.count_eq_zero_of_not_mem hr, ?_, ?_⟩
    · exact Nat.lt_succ_of_le ((length_incident hw ⟨e.1, h₁⟩).trans_le (hd ⟨e.1, h₁⟩))
    · exact Nat.lt_succ_of_le ((length_incident hw ⟨e.2, h₂⟩).trans_le (hd ⟨e.2, h₂⟩))

section PolynomialTime

open PolyRaw (pair fst snd snd_fst snd_snd natAdd natMul const cons singleton comp boolOp)

private theorem polyNot {α : Type} [BitstringEncoding α] {f : α → Bool}
    (hf : PolyRaw f) : PolyRaw fun a => !f a :=
  (PolyRaw.ite hf (const false) (const true)).congr fun a => by cases f a <;> rfl

private theorem polyPairEq : PolyRaw (fun p : Edge × Edge => decide (p.1 = p.2)) := by
  refine (boolOp Bool.and (p := fun p : Edge × Edge => decide (p.1.1 = p.2.1))
    (q := fun p : Edge × Edge => decide (p.1.2 = p.2.2))
    (comp (pair (comp fst fst) snd_fst) PolyRaw.natEq)
    (comp (pair (comp fst snd) snd_snd) PolyRaw.natEq)).congr ?_
  intro a
  simp [Prod.ext_iff]

private theorem polyFilter {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun a : α × β => p a.1 a.2)) :
    PolyRaw (fun a => (l a).filter (p a)) := by
  refine (PolyRaw.listFlatMap (f := fun a b => if p a b then [b] else []) hl
    (PolyRaw.ite hp (singleton snd) PolyRaw.nil)).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons b bs ih => cases h : p a b <;> simp [h, ih]

private theorem polyAll {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun a : α × β => p a.1 a.2)) :
    PolyRaw (fun a => (l a).all (p a)) := by
  have hn := polyFilter (p := fun a b => !p a b) hl (polyNot hp)
  refine (comp (pair (comp hn PolyRaw.length) (const 0)) PolyRaw.natEq).congr fun a => ?_
  apply Bool.eq_iff_iff.mpr
  simp

private theorem polyCountEdge :
    PolyRaw (fun p : List Edge × Edge => p.1.count p.2) := by
  have hf := polyFilter (p := fun (p : List Edge × Edge) (e : Edge) => decide (e = p.2)) fst
    (comp (pair snd (comp fst snd)) polyPairEq)
  simpa only [List.count_eq_length_filter, beq_eq_decide] using comp hf PolyRaw.length

private theorem polyIncident :
    PolyRaw (fun p : List Edge × ℕ => (incident p.1 p.2).length) := by
  have hf := polyFilter (p := fun (p : List Edge × ℕ) (e : Edge) =>
      decide (e.1 = p.2) || decide (e.2 = p.2)) fst
    (boolOp Bool.or
      (comp (pair snd_fst (comp fst snd)) PolyRaw.natEq)
      (comp (pair snd_snd (comp fst snd)) PolyRaw.natEq))
  exact comp hf PolyRaw.length

private theorem polyCheck : PolyRaw check := by
  let eL : (MaxCutInstance × Edge) → ℕ := fun p => p.2.1
  let eR : (MaxCutInstance × Edge) → ℕ := fun p => p.2.2
  have hl : PolyRaw eL := snd_fst
  have hr : PolyRaw eR := snd_snd
  have hn : PolyRaw (fun p : MaxCutInstance × Edge => p.1.1) := comp fst fst
  have hes : PolyRaw (fun p : MaxCutInstance × Edge => p.1.2.1) :=
    comp (g := fun i : MaxCutInstance => i.2.1) fst snd_fst
  have hcount := comp (pair hes snd) polyCountEdge
  have hrev := comp (pair hes (pair hr hl)) polyCountEdge
  have hiL := comp (pair hes hl) polyIncident
  have hiR := comp (pair hes hr) polyIncident
  unfold check
  apply boolOp Bool.and (comp (pair (const 0) snd_snd) PolyRaw.natLt)
  apply polyAll (p := edgeCheck) snd_fst
  unfold edgeCheck
  exact boolOp Bool.and (comp (pair hl hn) PolyRaw.natLt)
    (boolOp Bool.and (comp (pair hr hn) PolyRaw.natLt)
    (boolOp Bool.and (polyNot (comp (pair hl hr) PolyRaw.natEq))
    (boolOp Bool.and (comp (pair hcount (const 2)) PolyRaw.natLt)
    (boolOp Bool.and (comp (pair hrev (const 0)) PolyRaw.natEq)
    (boolOp Bool.and (comp (pair hiL (const 4)) PolyRaw.natLt)
      (comp (pair hiR (const 4)) PolyRaw.natLt))))))

private theorem polySubdivide : PolyRaw subdivide := by
  have hlen : PolyRaw (fun i : MaxCutInstance => 2 * i.2.1.length) :=
    natMul (const 2) (comp snd_fst PolyRaw.length)
  unfold subdivide
  apply pair (natAdd fst hlen)
  apply pair _ (natAdd snd_snd hlen)
  change PolyRaw (fun i : MaxCutInstance => twoSubdivisionEdges i.1 i.2.1)
  rw [show (fun i : MaxCutInstance => twoSubdivisionEdges i.1 i.2.1) =
    fun i => i.2.1.zipIdx.flatMap (fun p => pathEdges i.1 p.1 p.2) from rfl]
  apply PolyRaw.listFlatMapIdx snd_fst (f := fun i p => pathEdges i.1 p.1 p.2)
  have hleft : PolyRaw (fun p : MaxCutInstance × (Edge × ℕ) => p.2.1.1) := comp snd_fst fst
  have hright : PolyRaw (fun p : MaxCutInstance × (Edge × ℕ) => p.2.1.2) := comp snd_fst snd
  have hx : PolyRaw (fun p : MaxCutInstance × (Edge × ℕ) => p.1.1 + 2 * p.2.2) :=
    natAdd (comp fst fst) (natMul (const 2) snd_snd)
  have hy := comp hx PolyRaw.succ
  exact cons (pair hleft hx) (cons (pair hx hy) (singleton (pair hy hright)))

private def rejected : MaxCutInstance := (0, [], 1)

private def convertInstance (i : MaxCutInstance) : MaxCutInstance :=
  if check i then subdivide i else rejected

private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := MaxCutInstance) x).elim rejected convertInstance)

private theorem polyReduce : IsPolyTime reduce := by
  have h := PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
        polyCanonical_nat)) polyCanonical_nat))
    (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
      (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat))
        FrameLoop.polyDecodable_nat))
    (PolyRaw.ite polyCheck polySubdivide (const rejected)) rejected
  exact IsPolyTime.comp h MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

end PolynomialTime

private theorem reduce_correct (x : List Bool) :
    SimpleMaxCutDegreeThree.simpleMaxCutDegreeThreeDec x =
      simpleMaxCutTwoIntervalDec (reduce x) := by
  classical
  have reject : simpleMaxCutTwoIntervalDec (bitEncode rejected) = false := by
    simp [simpleMaxCutTwoIntervalDec, bitDecode_bitEncode, WellFormed, rejected]
  cases hd : bitDecode (α := MaxCutInstance) x with
  | none => simpa [SimpleMaxCutDegreeThree.simpleMaxCutDegreeThreeDec, hd, reduce] using reject.symm
  | some i =>
    have hs : reduce x = bitEncode (convertInstance i) := by simp [reduce, hd]
    rw [hs]
    simp only [SimpleMaxCutDegreeThree.simpleMaxCutDegreeThreeDec, hd]
    by_cases hc : check i = true
    · have hw := (check_iff i).mp hc
      rcases i with ⟨n, es, k⟩
      have he : EndpointsIn n es := fun e he => ⟨(hw.1.2 e he).1, (hw.1.2 e he).2.1⟩
      have hk : 0 < k := hw.2.2
      have ht : (WellFormed (subdivide (n, es, k)) ∧
          SimpleMaxCutTwoIntervalFeasible (subdivide (n, es, k))) ↔
          MaxCutFeasible (n, es, k) := by
        constructor
        · intro h
          exact (subdivide_feasible he).mp h.2
        · intro hf
          have hb : k ≤ es.length := by
            obtain ⟨_, _, cut, hcut, hlen, _⟩ := hf
            exact hlen.trans hcut.length_le
          refine ⟨⟨subdivide_simple he, subdivide_intervals he, ?_, ?_⟩,
            (subdivide_feasible he).mpr hf⟩
          · change 1 ≤ k + 2 * es.length
            omega
          · change k + 2 * es.length ≤ (twoSubdivisionEdges n es).length
            rw [length_edges]
            omega
      apply Bool.eq_iff_iff.mpr
      simp [convertInstance, hc, simpleMaxCutTwoIntervalDec, bitDecode_bitEncode, ht, hw,
        SimpleMaxCutDegreeThree.SimpleMaxCutDegreeThreeFeasible]
    · have hw : ¬ SimpleMaxCutDegreeThree.WellFormed i := fun h => hc ((check_iff i).mpr h)
      simp [convertInstance, hc, hw, reject]

/-- **SAT reduces to SIMPLE MAX CUT on 2-interval graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Adhikary, Bose, Mukherjee and Roy (2023), Theorem 1
(interval graphs are 2-interval graphs); ISGCI (gc_40). -/
public theorem satDec_polyManyOneRed_simpleMaxCutTwoInterval :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec simpleMaxCutTwoIntervalDec
    := by
  obtain ⟨f, hf, h⟩ := SimpleMaxCutDegreeThree.satDec_polyManyOneRed_simpleMaxCutDegreeThree
  exact ⟨reduce ∘ f, IsPolyTime.comp hf polyReduce, fun x => (h x).trans (reduce_correct (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTwoInterval
