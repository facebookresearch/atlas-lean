/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionDefs
public import CSLibExt.Complexity.NPComplete.CPGRecognitionDefs
import Mathlib.Data.List.Chain

/-!
# Encoding a positive grid path by its vertices

Keeping the first and last points separate makes positivity automatic. Consecutive
pairs of points test the steps, in either orientation when comparing two paths.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CPGRecognition.Certificate

open SimpleGraph (Walk)

/-- Coordinates in a certificate, before checking the grid bounds. -/
abbrev Point := ℕ × ℕ

/-- First point, interior points and last point of one path. -/
abbrev Trace := Point × List Point × Point

/-- The points of a trace, in order. -/
def points (t : Trace) : List Point := t.1 :: (t.2.1 ++ [t.2.2])

/-- Consecutive ordered pairs in the trace. The second list is one element shorter. -/
def steps (t : Trace) : List (Point × Point) := (points t).zip (t.2.1 ++ [t.2.2])

/-- Two points are one grid step apart. -/
abbrev Step := BkVPGRecognition.GridAdj

/-- Trace tests for the grid of side `N`. -/
def Valid (N : ℕ) (t : Trace) : Prop :=
  (points t).Nodup ∧ (∀ p ∈ points t, p.1 < N ∧ p.2 < N) ∧
    ∀ e ∈ steps t, Step e.1 e.2

/-- Two traces share no undirected step, and each common point is an endpoint of
at least one of the two. -/
def Separated (t u : Trace) : Prop :=
  (∀ e ∈ steps t, ∀ f ∈ steps u, e ≠ f ∧ e ≠ f.swap) ∧
    ∀ p ∈ points t, p ∈ points u → p = t.1 ∨ p = t.2.2 ∨ p = u.1 ∨ p = u.2.2

/-- A contact between traces. -/
def Touch (t u : Trace) : Prop := ∃ p ∈ points t, p ∈ points u

variable {N : ℕ} {a b c d : Fin N × Fin N} {p : (grid N).Walk a b}
  {q : (grid N).Walk c d} {t u : Trace}

/-- Forget the finite coordinate bounds of a point. -/
def coord (a : Fin N × Fin N) : Point := (a.1.val, a.2.val)

private lemma inj : Function.Injective (coord (N := N)) := by
  intro x y h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

private lemma adj : (grid N).Adj a b ↔ Step (coord a) (coord b) := by
  simp only [grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Step,
    BkVPGRecognition.GridAdj, coord, Fin.ext_iff, and_comm, or_comm]

private lemma chain_steps (l : List Point) :
    l.IsChain Step ↔ ∀ e ∈ l.zip l.tail, Step e.1 e.2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l => simp [List.isChain_cons_cons, ih]

/-- A walk realizes the trace when its entire support is listed in order. -/
def Lists (p : (grid N).Walk a b) (t : Trace) : Prop := p.support.map coord = points t

theorem Lists.ends (h : Lists p t) : coord a = t.1 ∧ coord b = t.2.2 := by
  have hn : p.support.map coord ≠ [] := by simp
  have e : (p.support.map coord).head hn = t.1 := by
    simp only [show p.support.map coord = points t from h, points, List.head_cons]
  have f : (p.support.map coord).getLast hn = t.2.2 := by
    have he : p.support.map coord = (t.1 :: t.2.1) ++ [t.2.2] := h
    simp only [he, List.getLast_append_singleton]
  rw [List.head_map, Walk.head_support] at e
  rw [List.getLast_map, Walk.getLast_support] at f
  exact ⟨e, f⟩

theorem Lists.valid (h : Lists p t) (hp : p.IsPath) : Valid N t := by
  have eq : steps t = (points t).zip (points t).tail := rfl
  rw [Valid, eq, ← h, ← chain_steps, List.isChain_map]
  refine ⟨hp.support_nodup.map inj, ?_, p.isChain_adj_support.imp fun _ _ h' => adj.mp h'⟩
  rintro _ he
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
  exact ⟨x.1.isLt, x.2.isLt⟩

/-- The trace of any positive grid path can be chosen with no more than `N²`
interior points. -/
theorem trace_of_path (hp : p.IsPath) (hn : 0 < p.length) :
    ∃ t, Lists p t ∧ t.2.1.length ≤ N * N := by
  have htail : p.support.tail ≠ [] := List.ne_nil_of_mem
    (Walk.end_mem_tail_support (Walk.not_nil_iff_lt_length.mpr hn))
  let l := p.support.tail
  refine ⟨(coord a, l.dropLast.map coord, coord (l.getLast htail)), ?_, ?_⟩
  · change _ = coord a :: (l.dropLast.map coord ++ [coord (l.getLast htail)])
    rw [← List.map_singleton, ← List.map_append, List.dropLast_append_getLast]
    exact congrArg (List.map coord) p.cons_tail_support.symm
  · have hb := hp.length_lt
    simp only [Fintype.card_prod, Fintype.card_fin] at hb
    simp only [l, List.length_map, List.length_dropLast, List.length_tail, Walk.length_support]
    omega

/-- Validity is preserved when enlarging the square. -/
theorem Valid.mono {K : ℕ} (h : Valid N t) (hle : N ≤ K) : Valid K t :=
  ⟨h.1, fun x hx => ⟨(h.2.1 x hx).1.trans_le hle, (h.2.1 x hx).2.trans_le hle⟩, h.2.2⟩

/-- Reconstruct a positive simple walk from a trace passing the finite tests. -/
theorem Valid.walk (h : Valid N t) :
    ∃ (a b : Fin N × Fin N) (p : (grid N).Walk a b), Lists p t ∧ p.IsPath ∧ 0 < p.length := by
  have hl : ∃ l : List (Fin N × Fin N), l.map coord = points t := by
    let f (x : {x // x ∈ points t}) : Fin N × Fin N :=
      (⟨x.1.1, (h.2.1 _ x.2).1⟩, ⟨x.1.2, (h.2.1 _ x.2).2⟩)
    refine ⟨(points t).attach.map f, ?_⟩
    rw [List.map_map]
    exact (List.attach_map_val (l := points t) (f := id)).trans (List.map_id _)
  obtain ⟨l, hl⟩ := hl
  have hn : l ≠ [] := by rintro rfl; simp [points] at hl
  have hc : l.IsChain (grid N).Adj := by
    have hh : (points t).IsChain Step := (chain_steps _).mpr h.2.2
    rw [← hl, List.isChain_map] at hh
    exact hh.imp fun _ _ ha => adj.mpr ha
  refine ⟨_, _, Walk.ofSupport l hn hc, ?_, ?_, ?_⟩
  · rw [Lists, Walk.support_ofSupport]; exact hl
  · rw [Walk.isPath_def, Walk.support_ofSupport]
    exact List.Nodup.of_map coord (by rw [hl]; exact h.1)
  · rw [Walk.length_ofSupport]
    have he := congrArg List.length hl
    simp only [points, List.length_map, List.length_cons, List.length_append,
      List.length_nil] at he
    omega

private lemma Lists.edge_list (h : Lists p t) :
    p.edges.map (Sym2.map coord) = (steps t).map (fun e => s(e.1, e.2)) := by
  change _ = ((points t).zip (points t).tail).map _
  rw [← h, ← List.map_tail, List.map_zip_eq_zipWith, List.zipWith_map,
    Walk.edges_eq_zipWith_support, List.map_zipWith]
  rfl

private lemma Lists.shared (h : Lists p t) (k : Lists q u) (x : Point) :
    x ∈ points t ∧ x ∈ points u ↔ ∃ z ∈ p.support, z ∈ q.support ∧ coord z = x := by
  rw [← h, ← k, List.mem_map, List.mem_map]
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, ⟨y, hy, he⟩⟩
    exact ⟨z, hz, inj he ▸ hy, rfl⟩
  · rintro ⟨z, hz, hy, rfl⟩; exact ⟨⟨z, hz, rfl⟩, z, hy, rfl⟩

theorem Lists.touch (h : Lists p t) (k : Lists q u) :
    Touch t u ↔ ∃ z ∈ p.support, z ∈ q.support := by
  constructor
  · rintro ⟨x, hx, hy⟩
    obtain ⟨z, hz, hu, _⟩ := (h.shared k x).mp ⟨hx, hy⟩
    exact ⟨z, hz, hu⟩
  · rintro ⟨z, hz, hu⟩
    exact ⟨coord z, (h.shared k _).mpr ⟨z, hz, hu, rfl⟩⟩

private lemma edge_eq (e f : Point × Point) :
    s(e.1, e.2) = s(f.1, f.2) ↔ e = f ∨ e = f.swap := by
  simp only [Sym2.eq_iff, Prod.ext_iff, Prod.fst_swap, Prod.snd_swap]

private lemma Lists.disjoint (h : Lists p t) (k : Lists q u) :
    (∀ e ∈ steps t, ∀ f ∈ steps u, e ≠ f ∧ e ≠ f.swap) ↔
      ∀ e ∈ p.edges, e ∉ q.edges := by
  constructor
  · intro hd e he he'
    have hu := List.mem_map_of_mem (f := Sym2.map coord) he
    have hv := List.mem_map_of_mem (f := Sym2.map coord) he'
    rw [h.edge_list, List.mem_map] at hu
    rw [k.edge_list, List.mem_map] at hv
    obtain ⟨i, hi, h₁⟩ := hu
    obtain ⟨j, hj, h₂⟩ := hv
    exact not_or.mpr (hd i hi j hj) ((edge_eq i j).mp (h₁.trans h₂.symm))
  · intro hd i hi j hj
    apply not_or.mp
    intro he
    have hu := List.mem_map_of_mem (f := fun e => s(e.1, e.2)) hi
    have hv := List.mem_map_of_mem (f := fun e => s(e.1, e.2)) hj
    rw [← h.edge_list, List.mem_map] at hu
    rw [← k.edge_list, List.mem_map] at hv
    obtain ⟨e, he', h₁⟩ := hu
    obtain ⟨f, hf', h₂⟩ := hv
    have ef := Sym2.map.injective inj (h₁.trans (((edge_eq i j).mpr he).trans h₂.symm))
    exact hd e he' (ef.symm ▸ hf')

/-- Checking shared points and unordered steps on the lists is equivalent to checking
interior disjointness on the walks. -/
theorem Lists.separated (h : Lists p t) (k : Lists q u) :
    Separated t u ↔ (∀ e ∈ p.edges, e ∉ q.edges) ∧
      ∀ z ∈ p.support, z ∈ q.support → z = a ∨ z = b ∨ z = c ∨ z = d := by
  rw [Separated, h.disjoint k, and_congr_right_iff]
  intro _
  constructor
  · intro hs z hp hq
    obtain ⟨hu, hv⟩ := (h.shared k _).mpr ⟨z, hp, hq, rfl⟩
    simpa only [← h.ends.1, ← h.ends.2, ← k.ends.1, ← k.ends.2, inj.eq_iff] using hs _ hu hv
  · intro hs x hu hv
    obtain ⟨z, hp, hq, rfl⟩ := (h.shared k _).mp ⟨hu, hv⟩
    simpa only [← h.ends.1, ← h.ends.2, ← k.ends.1, ← k.ends.2, inj.eq_iff] using hs _ hp hq

end MetaMathlibExt.Complexity.NPComplete.CPGRecognition.Certificate
