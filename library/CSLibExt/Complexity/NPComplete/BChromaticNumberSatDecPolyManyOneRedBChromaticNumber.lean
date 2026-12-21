/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import MathlibExt.Computability.TuringMachine.Iteration
public import CSLibExt.Complexity.NPComplete.BChromaticNumberDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BChromaticNumber

/-!
# SAT reduces to B-CHROMATIC NUMBER

For a graph with `m` edges, the reduction builds a clique with one vertex per edge and adds
three disjoint stars. A b-coloring with at least `m + 3` colors must use the clique vertices
and star centers as its witnesses. Each clique vertex must see the three star-center colors
on its three remaining neighbors, two of which represent the original endpoints.
Conversely, a proper 3-coloring gives such a b-coloring of the constructed graph.
-/

open Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt ComplexityTheory BitstringEncoding

private abbrev Edges := List (ℕ × ℕ)

/-- The first three centers are the centers of the stars. -/
private def bound (es : Edges) : ℕ := es.length + 3

private def original (es : Edges) (u : ℕ) : ℕ := bound es + u

private def spare (n : ℕ) (es : Edges) (i : ℕ) : ℕ := bound es + n + i

private def leaf (n : ℕ) (es : Edges) (p j : ℕ) : ℕ :=
  bound es + n + es.length + p * bound es + j

private def order (n : ℕ) (es : Edges) : ℕ := leaf n es 3 0

/-- The neighbors of an edge center outside the clique. -/
private def slots (n : ℕ) (es : Edges) (i : Fin es.length) : List ℕ :=
  let e := es[i.val]'(i.isLt)
  [original es e.1, original es e.2, spare n es i]

private def cliqueRow (m i : ℕ) : List ℕ :=
  ((List.range m).filter (fun j => i < j)).map (3 + ·)

private def rays (n : ℕ) (es : Edges) (p : ℕ) : List ℕ :=
  ((List.range (bound es)).filter (fun j => decide (j ≠ p))).map (leaf n es p)

private def row (n : ℕ) (es : Edges) (p : ℕ) : List ℕ :=
  if p < 3 then rays n es p else
    if h : p - 3 < es.length then cliqueRow es.length (p - 3) ++ slots n es ⟨p - 3, h⟩
    else []

private def gadget (n : ℕ) (es : Edges) : BChromaticNumberInstance :=
  (order n es, (List.range (bound es)).flatMap (fun p => (row n es p).map (p, ·)), bound es)

private theorem row_star {n : ℕ} {es : Edges} {p : ℕ} (hp : p < 3) :
    row n es p = rays n es p := ite_eq_left hp

private theorem row_clique (n : ℕ) (es : Edges) (i : Fin es.length) :
    row n es (3 + i.val) = cliqueRow es.length i ++ slots n es i := by
  have h : ¬ 3 + i.val < 3 := by omega
  have he : 3 + i.val - 3 = i.val := by omega
  simp [row, h, he, i.isLt]

private theorem mem_rays {n p v : ℕ} {es : Edges} :
    v ∈ rays n es p ↔ ∃ j < bound es, j ≠ p ∧ v = leaf n es p j := by
  simp only [rays, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq, and_assoc]
  simp only [eq_comm]

private theorem mem_cliqueRow {m i v : ℕ} :
    v ∈ cliqueRow m i ↔ ∃ j < m, i < j ∧ v = 3 + j := by
  simp only [cliqueRow, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq, and_assoc]
  simp only [eq_comm]

private theorem mem_edges {n : ℕ} {es : Edges} {u v : ℕ} :
    (u, v) ∈ (gadget n es).2.1 ↔ u < bound es ∧ v ∈ row n es u := by
  simp [gadget, List.mem_flatMap]

private theorem endpoints {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {u v : ℕ}
    (h : (u, v) ∈ (gadget n es).2.1) : u < v ∧ v < order n es := by
  obtain ⟨hu, hv⟩ := mem_edges.mp h
  by_cases hp : u < 3
  · rw [row_star hp, mem_rays] at hv
    obtain ⟨j, hj, -, rfl⟩ := hv
    have hm := Nat.mul_le_mul_right (bound es) (show u + 1 ≤ 3 by omega)
    simp only [Nat.add_mul, one_mul] at hm
    unfold order leaf bound at *
    omega
  · let i : Fin es.length := ⟨u - 3, by unfold bound at hu; omega⟩
    have heq : u = 3 + i.val := by simp [i]; omega
    rw [heq, row_clique, List.mem_append] at hv
    rcases hv with hv | hv
    · obtain ⟨j, hj, hij, rfl⟩ := mem_cliqueRow.mp hv
      unfold order leaf bound
      omega
    · have he := hb (es[i.val]'(i.isLt)) (List.getElem_mem i.isLt)
      simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;>
        simp only [original, spare, order, leaf, bound] at * <;> omega

private theorem wellFormed_gadget {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) : WellFormed (gadget n es) := by
  have hrange (e : ℕ × ℕ) (he : e ∈ es) : e.1 < n ∧ e.2 < n := ⟨(hb e he).1, (hb e he).2.1⟩
  refine ⟨?_, ?_⟩
  · apply List.nodup_flatMap.mpr
    constructor
    · intro p hp
      rw [List.mem_range] at hp
      apply List.Nodup.map (by intro a b h; exact (Prod.mk.inj h).2)
      by_cases h : p < 3
      · rw [row_star h]
        exact (List.nodup_range.filter _).map (by intro a b h; exact Nat.add_left_cancel h)
      · let i : Fin es.length := ⟨p - 3, by unfold bound at hp; omega⟩
        have heq : p = 3 + i.val := by simp [i]; omega
        rw [heq, row_clique, List.nodup_append]
        obtain ⟨h₁, h₂, hne⟩ := hb (es[i.val]'(i.isLt)) (List.getElem_mem i.isLt)
        refine ⟨(List.nodup_range.filter _).map (by intro a b h; exact Nat.add_left_cancel h),
          ?_, ?_⟩
        · simp [slots, original, spare]
          omega
        · intro a ha b hb' hab
          obtain ⟨j, hj, -, rfl⟩ := mem_cliqueRow.mp ha
          simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hb'
          rcases hb' with rfl | rfl | rfl <;>
            simp only [original, spare, bound] at hab <;> omega
    · apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro p q _ _ hne e hp hq
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp
      obtain ⟨b, -, h⟩ := List.mem_map.mp hq
      exact hne (Prod.mk.inj h).1.symm
  · rintro ⟨u, v⟩ he
    obtain ⟨hlt, hv⟩ := endpoints hrange he
    exact ⟨hlt.trans hv, hv, hlt.ne, fun hr => (endpoints hrange hr).1.not_gt hlt⟩

/-- A center has its own numerical label as a vertex. -/
private def center {n : ℕ} {es : Edges} (p : Fin (bound es)) : Fin (order n es) :=
  ⟨p.val, by have := p.isLt; unfold order leaf; omega⟩

private theorem adj_iff {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (u v : Fin (order n es)) :
    (Graph (gadget n es)).Adj u v ↔
      (u.val, v.val) ∈ (gadget n es).2.1 ∨ (v.val, u.val) ∈ (gadget n es).2.1 := by
  change (edgeGraph (order n es) (gadget n es).2.1).Adj u v ↔ _
  rw [edgeGraph, SimpleGraph.fromRel_adj]
  exact ⟨And.right, fun h => ⟨fun hEq => by
    subst v
    exact (endpoints hb (h.elim id id)).1.false, h⟩⟩

private theorem row_cases {n : ℕ} {es : Edges} {p v : ℕ} (hp : p < bound es)
    (hv : v ∈ row n es p) :
    (p < 3 ∧ v ∈ rays n es p) ∨
    ∃ i : Fin es.length, p = 3 + i.val ∧
      (v ∈ cliqueRow es.length i ∨ v ∈ slots n es i) := by
  by_cases h : p < 3
  · exact Or.inl ⟨h, row_star h ▸ hv⟩
  · let i : Fin es.length := ⟨p - 3, by unfold bound at hp; omega⟩
    have heq : p = 3 + i.val := by simp [i]; omega
    rw [heq, row_clique, List.mem_append] at hv
    exact Or.inr ⟨i, heq, hv⟩

private theorem slot_range {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {i : Fin es.length} {v : ℕ}
    (hv : v ∈ slots n es i) : bound es ≤ v ∧ v < leaf n es 0 0 := by
  have hi := i.isLt
  have he := hb (es[i.val]'(i.isLt)) (List.getElem_mem hi)
  simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl <;> simp only [original, spare, leaf] <;> omega

private theorem ray_center_unique {n : ℕ} {es : Edges} {p q v : ℕ}
    (hp : v ∈ rays n es p) (hq : v ∈ rays n es q) : p = q := by
  obtain ⟨i, hi, -, hep⟩ := mem_rays.mp hp
  obtain ⟨j, hj, -, heq⟩ := mem_rays.mp hq
  have hlt {a b : ℕ} (h : a < b) :
      a * bound es + bound es ≤ b * bound es := by
    simpa [Nat.add_mul] using Nat.mul_le_mul_right (bound es) (Nat.succ_le_of_lt h)
  unfold leaf at hep heq
  rcases lt_trichotomy p q with h | h | h
  · have := hlt h
    omega
  · exact h
  · have := hlt h
    omega

private theorem core_neighbors {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (i : Fin es.length)
    (v : Fin (order n es)) (hp : 3 + i.val < bound es)
    (h : (Graph (gadget n es)).Adj (center ⟨3 + i.val, hp⟩) v) :
    (3 ≤ v.val ∧ v.val < bound es) ∨ v.val ∈ slots n es i := by
  rcases (adj_iff hb ..).mp h with h | h
  · have hv := (mem_edges.mp h).2
    change v.val ∈ row n es (3 + i.val) at hv
    rw [row_clique, List.mem_append] at hv
    rcases hv with hv | hv
    · obtain ⟨j, hj, -, hv⟩ := mem_cliqueRow.mp hv
      exact Or.inl (by unfold bound; omega)
    · exact Or.inr hv
  · obtain ⟨hv, hr⟩ := mem_edges.mp h
    rcases row_cases hv hr with ⟨-, hs⟩ | ⟨j, hj, -⟩
    · obtain ⟨q, -, -, he⟩ := mem_rays.mp hs
      change 3 + i.val = _ at he
      unfold leaf at he
      omega
    · exact Or.inl ⟨by omega, hv⟩

private theorem color_bound {n k : ℕ} {es : Edges}
    (c : (Graph (gadget n es)).Coloring (Fin k)) (v : Fin (order n es)) (L : List ℕ)
    (hL : ∀ w, (Graph (gadget n es)).Adj v w → w.val ∈ L)
    (hv : ∀ b : Fin k, b ≠ c v → ∃ w, (Graph (gadget n es)).Adj v w ∧ c w = b) :
    k ≤ L.length + 1 := by
  classical
  let colors := c v :: L.map (fun x => if h : x < order n es then c ⟨x, h⟩ else c v)
  have hm (b : Fin k) : b ∈ colors := by
    by_cases h : b = c v
    · simp [colors, h]
    · obtain ⟨w, hw, hcw⟩ := hv b h
      exact List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨w.val, hL w hw, by
          have hsmall : w.val < order n es := w.isLt
          simpa only [dite_eq_left hsmall] using hcw⟩)
  have hs : Function.Surjective colors.get := fun b => List.mem_iff_get.mp (hm b)
  simpa [colors, Fintype.card_fin] using Fintype.card_le_of_surjective colors.get hs

private theorem witness_is_center {n k : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hk : bound es ≤ k)
    (c : (Graph (gadget n es)).Coloring (Fin k)) (v : Fin (order n es))
    (hv : ∀ b : Fin k, b ≠ c v → ∃ w, (Graph (gadget n es)).Adj v w ∧ c w = b) :
    v.val < bound es := by
  by_contra! h
  have incoming (w : Fin (order n es)) (hw : (Graph (gadget n es)).Adj v w) :
      w.val < bound es ∧ v.val ∈ row n es w.val := by
    rcases (adj_iff hb v w).mp hw with hw | hw
    · exact False.elim ((mem_edges.mp hw).1.not_ge h)
    · exact mem_edges.mp hw
  by_cases hs : ∃ p < 3, v.val ∈ rays n es p
  · obtain ⟨p, -, hp⟩ := hs
    have hL : ∀ w, (Graph (gadget n es)).Adj v w → w.val ∈ [p] := by
      intro w hw
      obtain ⟨hw, hr⟩ := incoming w hw
      rcases row_cases hw hr with ⟨-, hr⟩ | ⟨i, -, hr | hr⟩
      · simpa using ray_center_unique hr hp
      · obtain ⟨j, hj, -, he⟩ := mem_cliqueRow.mp hr
        unfold bound at h
        omega
      · obtain ⟨j, -, -, he⟩ := mem_rays.mp hp
        have hd := (slot_range hb hr).2
        simp only [leaf, zero_mul, Nat.add_zero] at he hd
        omega
    have hc := color_bound c v [p] hL hv
    simp only [List.length_singleton, bound] at hc hk
    omega
  · have hL : ∀ w, (Graph (gadget n es)).Adj v w →
        w.val ∈ (List.range es.length).map (3 + ·) := by
      intro w hw
      obtain ⟨hw, hr⟩ := incoming w hw
      rcases row_cases hw hr with ⟨hp, hr⟩ | ⟨i, hi, -⟩
      · exact (hs ⟨_, hp, hr⟩).elim
      · exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, hi.symm⟩
    have hc := color_bound c v _ hL hv
    simp only [List.length_map, List.length_range, bound] at hc hk
    omega

private theorem distinct_triple {α : Type} (p : Fin 3 → α) (hp : Function.Injective p)
    (a b d : α) (h : ∀ i, p i ∈ [a, b, d]) :
    (∃ i, p i = a) ∧ (∃ i, p i = b) ∧ a ≠ b := by
  have h01 := hp.ne (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := hp.ne (show (0 : Fin 3) ≠ 2 by decide)
  have h12 := hp.ne (show (1 : Fin 3) ≠ 2 by decide)
  have e0 := h 0
  have e1 := h 1
  have e2 := h 2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at e0 e1 e2
  rcases e0 with e0 | e0 | e0 <;> rcases e1 with e1 | e1 | e1 <;>
    rcases e2 with e2 | e2 | e2 <;>
    first
    | (exfalso; grind)
    | (refine ⟨?_, ?_, by grind⟩ <;>
        first | exact ⟨0, by grind⟩ | exact ⟨1, by grind⟩ | exact ⟨2, by grind⟩)

private theorem colProper_of_feasible {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (h : BChromaticNumberFeasible (gadget n es)) : ∃ g, ColProper g es := by
  classical
  obtain ⟨k, hk, c, hc⟩ := h
  change bound es ≤ k at hk
  choose w hcolor hsee using hc
  have hw (a : Fin k) : (w a).val < bound es :=
    witness_is_center hb hk c (w a) (by rw [hcolor a]; exact hsee a)
  let colors : Fin (bound es) → Fin k := fun a => c (center a)
  have hs : Function.Surjective colors := fun a => ⟨⟨(w a).val, hw a⟩, hcolor a⟩
  have hk' : k ≤ bound es := by simpa using Fintype.card_le_of_surjective colors hs
  have hi : Function.Injective colors :=
    (Fintype.bijective_iff_surjective_and_card colors).2
      ⟨hs, by simpa using Nat.le_antisymm hk hk'⟩ |>.1
  let palette : Fin 3 → Fin k := fun a => colors ⟨a.val, by have := a.isLt; unfold bound; omega⟩
  have hpi : Function.Injective palette := fun _ _ he =>
    Fin.ext (congrArg (Fin.val : Fin (bound es) → ℕ) (hi he))
  let readColor (b : Fin k) : Fin 3 := if h : ∃ a, palette a = b then h.choose else 0
  have read_palette (a : Fin 3) : readColor (palette a) = a := by
    have h : ∃ b, palette b = palette a := ⟨a, rfl⟩
    exact (dite_eq_left h).trans (hpi h.choose_spec)
  let g (u : ℕ) : Fin 3 :=
    if h : original es u < order n es then readColor (c ⟨original es u, h⟩) else 0
  refine ⟨g, fun e he => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  let i : Fin es.length := ⟨j, hj⟩
  change g (es[i.val]'(i.isLt)).1 ≠ g (es[i.val]'(i.isLt)).2
  have hir := i.isLt
  let ic : Fin (bound es) := ⟨3 + i.val, by unfold bound; omega⟩
  have hc' : w (colors ic) = center ic := by
    have he' : colors ⟨(w (colors ic)).val, hw _⟩ = colors ic := hcolor _
    exact Fin.ext (congrArg (Fin.val : Fin (bound es) → ℕ) (hi he'))
  let readVertex (v : ℕ) : Fin k := if h : v < order n es then c ⟨v, h⟩ else colors ic
  have hread (a : Fin 3) : palette a ∈ (slots n es i).map readVertex := by
    have hne : palette a ≠ colors ic := by
      intro h'
      have ha := a.isLt
      have hd := congrArg Fin.val (hi h')
      change a.val = 3 + i.val at hd
      omega
    obtain ⟨v, hv, hv'⟩ := hsee (colors ic) (palette a) hne
    rw [hc'] at hv
    rcases core_neighbors hb i v ic.isLt hv with ⟨hl, hr⟩ | hmem
    · have hd := congrArg Fin.val (hi (show colors ⟨v.val, hr⟩ = palette a from hv'))
      change v.val = a.val at hd
      have := a.isLt
      omega
    · exact List.mem_map.mpr ⟨v.val, hmem, by
        have hsmall : v.val < order n es := v.isLt
        simpa only [readVertex, dite_eq_left hsmall] using hv'⟩
  obtain ⟨⟨a, ha⟩, ⟨b, hb'⟩, hne⟩ := distinct_triple palette hpi
    (readVertex (original es (es[i.val]'(i.isLt)).1))
    (readVertex (original es (es[i.val]'(i.isLt)).2))
    (readVertex (spare n es i)) (by simpa only [slots, List.map_cons, List.map_nil] using hread)
  have h₁ := (hb (es[i.val]'(i.isLt)) (List.getElem_mem hir)).1
  have h₂ := (hb (es[i.val]'(i.isLt)) (List.getElem_mem hir)).2
  have hu : original es (es[i.val]'(i.isLt)).1 < order n es := by unfold original order leaf; omega
  have hv : original es (es[i.val]'(i.isLt)).2 < order n es := by unfold original order leaf; omega
  simp only [readVertex, hu, hv, dite_true] at ha hb' hne
  simp only [g, hu, hv, dite_true, ← ha, ← hb', read_palette]
  exact fun heq => hne (ha.symm.trans ((congrArg palette heq).trans hb'))

private def third (a b : Fin 3) : Fin 3 :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

private theorem triple_complete : ∀ a b : Fin 3, a ≠ b →
    ∀ q : Fin 3, q = a ∨ q = b ∨ q = third a b := by decide

private def paint (n : ℕ) (es : Edges) (g : ℕ → Fin 3) (x : ℕ) : ℕ :=
  if x < bound es then x else
  if x < bound es + n then (g (x - bound es)).val else
  if h : x - (bound es + n) < es.length then
    let e := es[x - (bound es + n)]
    (third (g e.1) (g e.2)).val
  else (x - leaf n es 0 0) % bound es

private theorem paint_center {n : ℕ} {es : Edges} {g : ℕ → Fin 3} {p : ℕ}
    (hp : p < bound es) : paint n es g p = p := ite_eq_left hp

private theorem paint_original {n u : ℕ} {es : Edges} {g : ℕ → Fin 3} (hu : u < n) :
    paint n es g (original es u) = (g u).val := by
  simp [paint, original, show ¬ bound es + u < bound es by omega, hu]

private theorem paint_spare {n : ℕ} {es : Edges} {g : ℕ → Fin 3} (i : Fin es.length) :
    paint n es g (spare n es i) =
      (third (g (es[i.val]'(i.isLt)).1) (g (es[i.val]'(i.isLt)).2)).val := by
  unfold paint spare
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  simp [i.isLt]

private theorem paint_leaf {n : ℕ} {es : Edges} {g : ℕ → Fin 3} {p j : ℕ}
    (hj : j < bound es) : paint n es g (leaf n es p j) = j := by
  rw [paint, ite_eq_right (by unfold leaf; omega), ite_eq_right (by unfold leaf; omega)]
  rw [dite_eq_right (by unfold leaf; omega)]
  have he : leaf n es p j - leaf n es 0 0 = p * bound es + j := by unfold leaf; omega
  rw [he, Nat.mul_add_mod_of_lt hj]

private theorem paint_lt (n : ℕ) (es : Edges) (g : ℕ → Fin 3) (x : ℕ) :
    paint n es g x < bound es := by
  unfold paint
  split_ifs
  · assumption
  · have := (g (x - bound es)).isLt
    unfold bound
    omega
  · exact lt_of_lt_of_le (Fin.isLt _) (by unfold bound; omega)
  · exact Nat.mod_lt _ (by unfold bound; omega)

private theorem paint_ne {n : ℕ} {es : Edges} {g : ℕ → Fin 3}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {p v : ℕ}
    (h : (p, v) ∈ (gadget n es).2.1) : paint n es g p ≠ paint n es g v := by
  obtain ⟨hp, hv⟩ := mem_edges.mp h
  rw [paint_center hp]
  rcases row_cases hp hv with ⟨-, hr⟩ | ⟨i, heq, hr | hr⟩
  · obtain ⟨j, hj, hne, rfl⟩ := mem_rays.mp hr
    rw [paint_leaf hj]
    exact hne.symm
  · obtain ⟨j, hj, hij, rfl⟩ := mem_cliqueRow.mp hr
    rw [paint_center (by unfold bound; omega)]
    omega
  · obtain ⟨h₁, h₂⟩ := hb (es[i.val]'(i.isLt)) (List.getElem_mem i.isLt)
    simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [paint_original h₁]
      have := (g (es[i.val]'(i.isLt)).1).isLt
      omega
    · rw [paint_original h₂]
      have := (g (es[i.val]'(i.isLt)).2).isLt
      omega
    · rw [paint_spare]
      have := (third (g (es[i.val]'(i.isLt)).1) (g (es[i.val]'(i.isLt)).2)).isLt
      omega

private theorem realize_row {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {g : ℕ → Fin 3}
    (p : Fin (bound es)) {v : ℕ} (hr : v ∈ row n es p) :
    ∃ w, (Graph (gadget n es)).Adj (center p) w ∧ paint n es g w.val = paint n es g v := by
  have he := mem_edges.mpr ⟨p.isLt, hr⟩
  let w : Fin (order n es) := ⟨v, (endpoints hb he).2⟩
  exact ⟨w, (adj_iff hb ..).2 (Or.inl he), rfl⟩

private theorem feasible_of_colProper {n : ℕ} {es : Edges} {g : ℕ → Fin 3}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hg : ColProper g es) :
    BChromaticNumberFeasible (gadget n es) := by
  let c : (Graph (gadget n es)).Coloring (Fin (bound es)) :=
    SimpleGraph.Coloring.mk (fun v => ⟨paint n es g v.val, paint_lt _ _ _ _⟩) (by
      intro u v h h'
      have he := congrArg (Fin.val : Fin (bound es) → ℕ) h'
      rcases (adj_iff hb u v).mp h with h | h
      · exact paint_ne hb h he
      · exact paint_ne hb h he.symm)
  have hc (p : Fin (bound es)) : c (center p) = p := Fin.ext (paint_center p.isLt)
  refine ⟨bound es, le_rfl, c, fun p => ⟨center p, hc p, ?_⟩⟩
  intro q hne
  have hreach {v : ℕ} (hr : v ∈ row n es p) (hv : paint n es g v = q.val) :
      ∃ w, (Graph (gadget n es)).Adj (center p) w ∧ c w = q := by
    obtain ⟨w, hw, hcw⟩ := realize_row (g := g) hb p hr
    exact ⟨w, hw, Fin.ext (hcw.trans hv)⟩
  by_cases hp : p.val < 3
  · rw [← Fin.val_ne_iff] at hne
    exact hreach (by rw [row_star hp, mem_rays]; exact ⟨q.val, q.isLt, hne, rfl⟩)
      (paint_leaf q.isLt)
  · have hpi := p.isLt
    let i : Fin es.length := ⟨p.val - 3, by unfold bound at hpi; omega⟩
    have hpe : p.val = 3 + i.val := by simp [i]; omega
    by_cases hq : q.val < 3
    · have hgood := hg (es[i.val]'(i.isLt)) (List.getElem_mem i.isLt)
      obtain ⟨h₁, h₂⟩ := hb (es[i.val]'(i.isLt)) (List.getElem_mem i.isLt)
      have hin {v : ℕ} (hv : v ∈ slots n es i) : v ∈ row n es p := by
        rw [hpe, row_clique]
        exact List.mem_append_right _ hv
      rcases triple_complete _ _ hgood ⟨q.val, hq⟩ with h | h | h
      · exact hreach (hin (by simp [slots]))
          ((paint_original h₁).trans (congrArg Fin.val h).symm)
      · exact hreach (hin (by simp [slots]))
          ((paint_original h₂).trans (congrArg Fin.val h).symm)
      · exact hreach (hin (by simp [slots]))
          ((paint_spare i).trans (congrArg Fin.val h).symm)
    · refine ⟨center q, (adj_iff hb ..).2 ?_, hc q⟩
      have hqi := q.isLt
      let j : Fin es.length := ⟨q.val - 3, by unfold bound at hqi; omega⟩
      have hqe : q.val = 3 + j.val := by simp [j]; omega
      have hrow (a b : Fin (bound es)) (l r : Fin es.length)
          (ha : a.val = 3 + l.val) (hb' : b.val = 3 + r.val) (hlt : a.val < b.val) :
          (a.val, b.val) ∈ (gadget n es).2.1 := by
        apply mem_edges.mpr
        refine ⟨a.isLt, ?_⟩
        rw [ha, row_clique]
        exact List.mem_append_left _ (mem_cliqueRow.mpr ⟨r.val, r.isLt, by omega, hb'⟩)
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
      · exact Or.inr (hrow q p j i hqe hpe h)
      · exact Or.inl (hrow p q i j hpe hqe h)

private theorem gadget_correct {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    bChromaticNumberDec (bitEncode (gadget n es)) = col3Dec (encodeE n es) := by
  have hr (e : ℕ × ℕ) (he : e ∈ es) : e.1 < n ∧ e.2 < n := ⟨(hb e he).1, (hb e he).2.1⟩
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, colorable_iff_exists_colProper hb]
  simp only [bChromaticNumberDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨fun h => ⟨hr, colProper_of_feasible hr h.2⟩,
    fun h => ⟨wellFormed_gadget hb, let ⟨_, hg⟩ := h.2; feasible_of_colProper hr hg⟩⟩

/-! ### Polynomial-time enumeration -/

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polySize polyLengthLe)
open Computability (encodeNat decodeNat decode_encodeNat)

private noncomputable def workspace (q : Polynomial ℕ) (ctx fuel acc : Bits) : Bits :=
  let pad := List.replicate ((Polynomial.X * q).eval (delimit fuel ++ ctx).length) false
  delimit fuel ++ (delimit pad ++ (delimit ctx ++ acc))

private theorem workspace_size (q : Polynomial ℕ) (ctx fuel acc : Bits) :
    (workspace q ctx fuel acc).length =
      2 * (fuel.length + ctx.length + (Polynomial.X * q).eval (delimit fuel ++ ctx).length)
        + 3 + acc.length := by
  simp only [workspace, List.length_append, length_delimit, List.length_replicate]
  omega

private def savedContext := firstFrame ∘ afterFrame ∘ afterFrame

private def savedOutput := afterFrame ∘ afterFrame ∘ afterFrame

private noncomputable def enumerateStep (q : Polynomial ℕ) (body : Bits → ℕ → Bits)
    (s : Bits) : Bits :=
  match firstFrame s with
  | [] => s
  | _ :: fuel =>
    let ctx := savedContext s
    let next := workspace q ctx fuel (body ctx fuel.length ++ savedOutput s)
    if next.length ≤ s.length then next else s

private theorem enumerateStep_workspace (q : Polynomial ℕ) (body : Bits → ℕ → Bits)
    (hbody : ∀ s, (body (afterFrame s) (firstFrame s).length).length ≤ q.eval s.length)
    (ctx fuel acc : Bits) (b : Bool) :
    enumerateStep q body (workspace q ctx (b :: fuel) acc) =
      workspace q ctx fuel (body ctx fuel.length ++ acc) := by
  have h := hbody (delimit fuel ++ ctx)
  simp only [firstFrame_delimit, afterFrame_delimit] at h
  let l := (delimit fuel ++ ctx).length
  have hl : (delimit (b :: fuel) ++ ctx).length = l + 2 := by
    simp [l, length_delimit]
    omega
  have hm := TM2Composition.eval_mono q (show l ≤ l + 2 by omega)
  have hpad : l * q.eval l + (body ctx fuel.length).length ≤ (l + 2) * q.eval (l + 2) := by
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hm) ((h.trans hm).trans (by omega))
  have hfit : (workspace q ctx fuel (body ctx fuel.length ++ acc)).length ≤
      (workspace q ctx (b :: fuel) acc).length := by
    simp only [workspace_size, Polynomial.eval_mul, Polynomial.eval_X, hl, ← show
      l = (delimit fuel ++ ctx).length from rfl, List.length_append, List.length_cons]
    omega
  simp only [enumerateStep, workspace, firstFrame_delimit, afterFrame_delimit, savedContext,
    savedOutput, Function.comp_apply]
  exact ite_eq_left hfit

private theorem enumerateStep_iterate (q : Polynomial ℕ) (body : Bits → ℕ → Bits)
    (hbody : ∀ s, (body (afterFrame s) (firstFrame s).length).length ≤ q.eval s.length)
    (ctx fuel acc : Bits) (t : ℕ) (ht : fuel.length ≤ t) :
    (enumerateStep q body)^[t] (workspace q ctx fuel acc) =
      workspace q ctx [] ((List.range fuel.length).flatMap (body ctx) ++ acc) := by
  induction fuel generalizing t acc with
  | nil =>
    rw [Function.iterate_fixed (f := enumerateStep q body) (by simp [workspace, enumerateStep])]
    simp
  | cons b fuel ih =>
    have ht0 : t ≠ 0 := by
      rintro rfl
      simp at ht
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
    rw [Function.iterate_succ_apply, enumerateStep_workspace q body hbody,
      ih _ _ (by simpa using ht)]
    simp [List.range_succ]

private theorem polyEnumerate {fuel : Bits → Bits} (hf : IsPolyTime fuel)
    {body : Bits → ℕ → Bits}
    (hb : IsPolyTime (fun s => body (afterFrame s) (firstFrame s).length)) :
    IsPolyTime (fun x => (List.range (fuel x).length).flatMap (body x)) := by
  have polyId : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  obtain ⟨q, hq⟩ := hb.length_bound
  have hwork {x y z : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y)
      (hz : IsPolyTime z) : IsPolyTime (fun s => workspace q (x s) (y s) (z s)) :=
    polyPack hy (polyPack ((polyPack hy hx).comp (polySize (Polynomial.X * q))) (polyPack hx hz))
  have hctx : IsPolyTime savedContext := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hout : IsPolyTime savedOutput := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have htail := polyFirstFrame.comp polyTail
  have hcall : IsPolyTime (fun s => body (savedContext s) (firstFrame s).tail.length) := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack htail hctx).comp hb
  let next (s : Bits) := workspace q (savedContext s) (firstFrame s).tail
    (body (savedContext s) (firstFrame s).tail.length ++ savedOutput s)
  have hn : IsPolyTime next := hwork hctx htail (polyAppend hcall hout)
  have hstep : IsPolyTime (enumerateStep q body) := by
    have hh := polyIte (polyFirstFrame.comp polyIsEmpty) polyId
      (polyIte ((polyPair polyId hn).comp polyLengthLe) hn polyId)
    convert hh using 1
    funext s
    cases h : firstFrame s <;> simp [enumerateStep, next, h]
  have hiter := hstep.iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits, Nat.add_zero]
    unfold enumerateStep
    split
    · rfl
    · dsimp only
      split_ifs <;> omega)
  have hin := hwork polyId hf (polyConst [])
  have hrun := (hin.comp hiter).comp hout
  convert hrun using 1
  funext x
  simp only [Function.comp_apply]
  rw [enumerateStep_iterate _ _ hq _ _ _ _ (by
    simp only [workspace_size, length_bitEncode_bits]
    omega)]
  simp [savedOutput, workspace]

/-! ### Writing the canonical encoding -/

private abbrev Binary (f : Bits → ℕ) : Prop := IsPolyTime (fun x => encodeNat (f x))

private theorem binaryConst (n : ℕ) : Binary (fun _ => n) := polyConst _

private theorem binaryValue {f : Bits → Bits} (hf : IsPolyTime f) :
    Binary (fun x => decodeNat (f x)) := by
  simpa only [Function.comp_def, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode] using
    hf.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat

private theorem binaryAdd {f g : Bits → ℕ} (hf : Binary f) (hg : Binary g) :
    Binary (fun x => f x + g x) := by
  simpa only [decode_encodeNat] using polyEncodeAdd hf hg

private theorem binaryMul {f g : Bits → ℕ} (hf : Binary f) (hg : Binary g) :
    Binary (fun x => f x * g x) := by
  simpa only [decode_encodeNat] using polyEncodeMul hf hg

private theorem binaryLt {f g : Bits → ℕ} (hf : Binary f) (hg : Binary g) :
    IsPolyTime (fun x => decide (f x < g x)) := by
  simpa only [decode_encodeNat] using polyNatLt hf hg

private theorem binaryNe {f g : Bits → ℕ} (hf : Binary f) (hg : Binary g) :
    IsPolyTime (fun x => decide (f x ≠ g x)) := by
  simpa only [decode_encodeNat, decide_not] using polyNotB (polyNatEq hf hg)

open GraphColoring.Hardness (reduceCol_range convF_encodeE)
open GraphColoring.Transducer (convF isPolyTime_convF)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private theorem binaryLength : Binary (fun x => x.length) := by
  have ht : IsPolyTime (fun x : Bits => List.replicate x.length true) := by
    have hs := polyScan (fun (_ : Unit) (_ : Bool) => ((), [true])) (fun _ => []) ()
    convert hs using 1
    funext x
    induction x with
    | nil => rfl
    | cons b x ih =>
      simp only [List.length_cons, List.replicate_succ, scan, List.singleton_append]
      rw [ih]
  have h := (((polyAppend ht (polyConst [false])).comp isPolyTime_convF).comp polyFirstFrame)
  convert h using 1
  funext x
  change encodeNat x.length = firstFrame (convF (encodeE x.length []))
  rw [convF_encodeE]
  change _ = firstFrame (delimit (bitEncode (x.length + 3 * 0)) ++ _)
  simp [BinaryNatEncoding.bitEncode_nat]

private def inputEdges : Bits → Bits := firstFrame ∘ afterFrame

private def edgeCounter : Bits → Bits := frameMarks ∘ inputEdges

private def inputSize (x : Bits) : ℕ := decodeNat (firstFrame x)

private def edgeCount (x : Bits) : ℕ := (edgeCounter x).length

private def quota (x : Bits) : ℕ := edgeCount x + 3

private def leafBase (x : Bits) : ℕ := quota x + inputSize x + edgeCount x

private def wire (a b : ℕ) : Bits := delimit (delimit (encodeNat a) ++ encodeNat b)

private theorem polyWire {f g : Bits → ℕ} (hf : Binary f) (hg : Binary g) :
    IsPolyTime (fun x => wire (f x) (g x)) := (polyPack hf hg).comp polyDelimit

private theorem polyEdgesField : IsPolyTime inputEdges := polyAfterFrame.comp polyFirstFrame

private theorem polyCounter : IsPolyTime edgeCounter := polyEdgesField.comp (polyScan _ _ _)

private theorem binaryCount : Binary edgeCount := polyCounter.comp binaryLength

private theorem binaryQuota : Binary quota := binaryAdd binaryCount (binaryConst 3)

private theorem binaryInputSize : Binary inputSize := binaryValue polyFirstFrame

private theorem binaryLeafBase : Binary leafBase :=
  binaryAdd (binaryAdd binaryQuota binaryInputSize) binaryCount

private def starWire (p : ℕ) (x : Bits) (j : ℕ) : Bits :=
  if j ≠ p then wire p (leafBase x + p * quota x + j) else []

private theorem polyStar (p : ℕ) :
    IsPolyTime (fun x => (List.range (quota x)).flatMap (starWire p x)) := by
  have hx := polyAfterFrame
  have hj : Binary (fun s => (firstFrame s).length) := polyFirstFrame.comp binaryLength
  have hp := binaryConst p
  have hv := binaryAdd
    (binaryAdd (hx.comp binaryLeafBase) (binaryMul hp (hx.comp binaryQuota))) hj
  have h := polyEnumerate (body := starWire p)
    (polyAppend polyCounter (polyConst [false, false, false]))
    (by simpa only [starWire, Function.comp_apply, decide_eq_true_eq] using
      polyIte (binaryNe hj hp) (polyWire hp hv) (polyConst []))
  simpa only [quota, edgeCount, List.length_append, List.length_cons, List.length_nil] using h

private def cliqueWire (i j : ℕ) : Bits := if i < j then wire (3 + i) (3 + j) else []

private theorem polyCliqueRow :
    IsPolyTime (fun s => (List.range (edgeCount (afterFrame s))).flatMap
      (cliqueWire (firstFrame s).length)) := by
  have hi : Binary (fun s => (firstFrame (afterFrame s)).length) :=
    (polyAfterFrame.comp polyFirstFrame).comp binaryLength
  have hj : Binary (fun s => (firstFrame s).length) := polyFirstFrame.comp binaryLength
  have h := polyEnumerate (body := fun x i => cliqueWire (firstFrame x).length i)
    (polyAfterFrame.comp polyCounter)
    (show IsPolyTime (fun s => cliqueWire (firstFrame (afterFrame s)).length
      (firstFrame s).length) from by
      simpa only [cliqueWire, decide_eq_true_eq] using polyIte (binaryLt hi hj)
        (polyWire (binaryAdd (binaryConst 3) hi) (binaryAdd (binaryConst 3) hj)) (polyConst []))
  exact h

private def endpointPayload (x : Bits) (i : ℕ) : Bits :=
  frameAt (encodeNat i) (inputEdges x)

private def slotBits (x : Bits) (i : ℕ) : Bits :=
  let p := endpointPayload x i
  wire (3 + i) (quota x + decodeNat (firstFrame p)) ++
  wire (3 + i) (quota x + decodeNat (afterFrame p)) ++
  wire (3 + i) (quota x + inputSize x + i)

private theorem polySlotBits :
    IsPolyTime (fun s => slotBits (afterFrame s) (firstFrame s).length) := by
  have hi : Binary (fun s => (firstFrame s).length) := polyFirstFrame.comp binaryLength
  have hc := binaryAdd (binaryConst 3) hi
  have hx := polyAfterFrame
  have hq := hx.comp binaryQuota
  have hp := polyFrameAt hi (hx.comp polyEdgesField)
  exact polyAppend (polyAppend (polyWire hc (binaryAdd hq (binaryValue (hp.comp polyFirstFrame))))
    (polyWire hc (binaryAdd hq (binaryValue (hp.comp polyAfterFrame)))))
    (polyWire hc (binaryAdd (binaryAdd hq (hx.comp binaryInputSize)) hi))

private def coreBits (x : Bits) (i : ℕ) : Bits :=
  (List.range (edgeCount x)).flatMap (cliqueWire i) ++ slotBits x i

private def convertGraph (x : Bits) : Bits :=
  delimit (encodeNat (leafBase x + 3 * quota x + 0)) ++
    (delimit (((List.range (quota x)).flatMap (starWire 0 x) ++
      (List.range (quota x)).flatMap (starWire 1 x) ++
      (List.range (quota x)).flatMap (starWire 2 x)) ++
      (List.range (edgeCount x)).flatMap (coreBits x)) ++ encodeNat (quota x))

private theorem polyConvert : IsPolyTime convertGraph :=
  polyPack (binaryAdd (binaryAdd binaryLeafBase (binaryMul (binaryConst 3) binaryQuota))
    (binaryConst 0)) (polyPack
    (polyAppend (polyAppend (polyAppend (polyStar 0) (polyStar 1)) (polyStar 2))
      (polyEnumerate (body := coreBits) polyCounter (polyAppend polyCliqueRow polySlotBits)))
    binaryQuota)

private theorem filter_wires (p : ℕ) (xs : List ℕ) (keep : ℕ → Bool) (label : ℕ → ℕ) :
    ((xs.filter keep).map label).flatMap (wire p) =
      xs.flatMap (fun j => if keep j then wire p (label j) else []) := by
  induction xs with
  | nil => rfl
  | cons j xs ih => cases h : keep j <;> simp [h, ih]

private theorem convertGraph_spec (n : ℕ) (es : Edges) :
    convertGraph (bitEncode ((n, es, 3) : GraphColoring.GraphColoringInstance)) =
      bitEncode (gadget n es) := by
  let x := bitEncode ((n, es, 3) : GraphColoring.GraphColoringInstance)
  change convertGraph x = _
  have henc : x = delimit (bitEncode n) ++ (delimit (bitEncode es) ++ bitEncode (3 : ℕ)) := rfl
  have hn : inputSize x = n := by
    simp [inputSize, henc, BinaryNatEncoding.bitEncode_nat, decode_encodeNat]
  have hes : inputEdges x = bitEncode es := by simp [inputEdges, henc]
  have hm : edgeCount x = es.length := by
    unfold edgeCount edgeCounter
    rw [Function.comp_apply, hes]
    have h := frameMarks_frames (es.map bitEncode)
    rw [bitEncode_eq_flatMap]
    simpa [List.flatMap, List.map_map, Function.comp_def] using congrArg List.length h
  have hq : quota x = bound es := by simp [quota, bound, hm]
  have hbase : leafBase x = bound es + n + es.length := by simp [leafBase, hq, hn, hm]
  have hs (p : ℕ) (hp : p < 3) :
      (List.range (quota x)).flatMap (starWire p x) = (row n es p).flatMap (wire p) := by
    rw [row_star hp, rays, filter_wires, hq]
    apply List.flatMap_congr
    intro j _
    simp [starWire, hbase, hq, leaf]
  have hcore (i : ℕ) (hi : i ∈ List.range es.length) :
      coreBits x i = (row n es (3 + i)).flatMap (wire (3 + i)) := by
    rw [List.mem_range] at hi
    let j : Fin es.length := ⟨i, hi⟩
    have hd : bitDecode (α := ℕ × ℕ) (endpointPayload x i) = some (es.get ⟨i, hi⟩) := by
      unfold endpointPayload
      rw [hes]
      have he : decodeNat (encodeNat i) < es.length := by simpa only [decode_encodeNat] using hi
      simpa only [decode_encodeNat, List.get_eq_getElem] using
        frameAt_decode (bitDecode_bitEncode es) he
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hd
    change some (decodeNat (firstFrame (endpointPayload x i))) = some (es.get ⟨i, hi⟩).1 at h₁
    change some (decodeNat (afterFrame (endpointPayload x i))) = some (es.get ⟨i, hi⟩).2 at h₂
    rw [show 3 + i = 3 + j.val from rfl, row_clique, List.flatMap_append, cliqueRow, filter_wires]
    simp [coreBits, slotBits, slots, j, hm, hn, hq, Option.some.inj h₁, Option.some.inj h₂,
      original, spare, List.append_assoc]
    rfl
  have hrange : List.range (bound es) = [0, 1, 2] ++ (List.range es.length).map (3 + ·) := by
    rw [bound, Nat.add_comm es.length 3, List.range_add]
    rfl
  change convertGraph x = delimit (encodeNat (order n es)) ++
    (delimit (bitEncode (gadget n es).2.1) ++ encodeNat (bound es))
  rw [bitEncode_eq_flatMap]
  change convertGraph x = delimit (encodeNat (order n es)) ++ (delimit
    (((List.range (bound es)).flatMap (fun p => (row n es p).map (p, ·))).flatMap
      (fun e => wire e.1 e.2)) ++ encodeNat (bound es))
  rw [List.flatMap_assoc, hrange, List.flatMap_append, List.flatMap_map]
  simp only [List.flatMap_map, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hc := List.flatMap_congr hcore
  unfold convertGraph
  rw [hs 0 (by decide), hs 1 (by decide), hs 2 (by decide), hm, hc]
  simp only [hbase, hq, order, leaf, List.append_assoc]

/-- **SAT reduces to B-CHROMATIC NUMBER.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Irving and Manlove (1999), Theorem 3.3. -/
public theorem satDec_polyManyOneRed_bChromaticNumber :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec bChromaticNumberDec := by
  refine ⟨fun x => convertGraph (convF (reduceCol x)),
    (isPolyTime_reduceCol.comp isPolyTime_convF).comp polyConvert, fun x => ?_⟩
  obtain ⟨n, es, h, hb⟩ := reduceCol_range x
  change Cslib.CookLevin.satDec x = bChromaticNumberDec (convertGraph (convF (reduceCol x)))
  rw [satDec_eq_col3Dec_reduceCol, h, convF_encodeE]
  change col3Dec (encodeE n es) =
    bChromaticNumberDec (convertGraph (bitEncode
      ((n + 3 * es.length, GraphColoring.Hardness.gad n es, 3) :
        GraphColoring.GraphColoringInstance)))
  rw [convertGraph_spec]
  obtain ⟨-, he⟩ := GraphColoring.Hardness.gad_good n es n le_rfl
    (fun e hm => ⟨(hb e hm).1, (hb e hm).2.1⟩)
  rw [gadget_correct (n := n + 3 * es.length) (es := GraphColoring.Hardness.gad n es)
    (fun e hm => ⟨(he e hm).2.1, (he e hm).2.2.1, (he e hm).2.2.2.1⟩)]
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, col3Dec_encodeE_eq_true]
  have hcolor := GraphColoring.Hardness.colorable_target_iff hb
  exact ⟨fun ⟨_, hc⟩ => ⟨fun e hm => ⟨(he e hm).2.1, (he e hm).2.2.1⟩, hcolor.mpr hc⟩,
    fun ⟨_, hc⟩ => ⟨fun e hm => ⟨(hb e hm).1, (hb e hm).2.1⟩, hcolor.mp hc⟩⟩

end MetaMathlibExt.Complexity.NPComplete.BChromaticNumber
