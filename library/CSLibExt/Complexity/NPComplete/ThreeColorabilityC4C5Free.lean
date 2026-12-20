/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityC4C5FreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.FixedKColorability
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.FinCases

/-!
# 3-COLORABILITY OF (C4,C5)-FREE GRAPHS belongs to NP

This module proves `threeColorabilityC4C5Free_mem_NP`: the decision problem
`threeColorabilityC4C5FreeDec` belongs to `Cslib.Complexity.NP`.

An instance `(n, E, K)` of 3-COLORABILITY OF `(C_4, C_5)`-FREE GRAPHS is a GRAPH 3-COLORABILITY
instance whose graph has no induced `C_4` and no induced `C_5`. Because every vertex of `C_4` and
`C_5` has degree 2, every vertex of an induced copy of `C_4` or `C_5` is an endpoint of some edge
in `E`. Thus induced `C_4` and `C_5` subgraphs are detected by scanning pairs and triples of edges
in `E` without enumerating the `n` vertices, using the polynomial-time frame loops of
`Cslib.Complexity.PolynomialEncoding.FrameLoop`. Conjoining this check with the polynomial-time
verifier from `FixedKColorability.fixedKColorabilityDec_mem_NP 3` yields an NP verifier for
`threeColorabilityC4C5FreeDec`.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC4C5Free

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyCombinePair)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open GraphColoring (GraphColoringInstance)

/-! ### Decoded induced-cycle checks on an edge list -/

/-- Whether an undirected edge `{a, b}` appears in `es` in either orientation. -/
private def adj (es : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  es.any fun e => (decide (e.1 = a) && decide (e.2 = b)) ||
    (decide (e.1 = b) && decide (e.2 = a))

private theorem adj_eq_true_iff (es : List (ℕ × ℕ)) (a b : ℕ) :
    adj es a b = true ↔ (a, b) ∈ es ∨ (b, a) ∈ es := by
  simp only [adj, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x, y⟩, hmem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl hmem
    · exact Or.inr hmem
  · rintro (h | h)
    · exact ⟨(a, b), h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(b, a), h, Or.inr ⟨rfl, rfl⟩⟩

private theorem adj_comm (es : List (ℕ × ℕ)) (a b : ℕ) : adj es a b = adj es b a := by
  rw [Bool.eq_iff_iff, adj_eq_true_iff, adj_eq_true_iff, or_comm]

private theorem adj_self_eq_false {n K : ℕ} {es : List (ℕ × ℕ)}
    (hw : GraphColoring.WellFormed (n, es, K)) (a : ℕ) : adj es a a = false := by
  rw [Bool.eq_false_iff]
  intro h
  rcases (adj_eq_true_iff es a a).mp h with hmem | hmem <;>
    exact (hw.2 (a, a) hmem).2.2.1 rfl

private theorem graph_adj_iff {n K : ℕ} {es : List (ℕ × ℕ)}
    (hw : GraphColoring.WellFormed (n, es, K)) (u v : Fin n) :
    (GraphColoring.Graph (n, es, K)).Adj u v ↔ adj es u.val v.val = true := by
  rw [adj_eq_true_iff]
  change (u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es)) ↔ _
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  intro huv
  subst huv
  rcases h with hmem | hmem <;> exact (hw.2 _ hmem).2.2.1 rfl

/-- Whether `(v0, v1, v2, v3)` forms an induced `C_4` in the graph with edge list `es`. -/
private def isC4 (es : List (ℕ × ℕ)) (v0 v1 v2 v3 : ℕ) : Bool :=
  !decide (v0 = v1) && !decide (v0 = v2) && !decide (v0 = v3) &&
    !decide (v1 = v2) && !decide (v1 = v3) && !decide (v2 = v3) &&
    adj es v0 v1 && adj es v1 v2 && adj es v2 v3 && adj es v3 v0 &&
    !adj es v0 v2 && !adj es v1 v3

/-- Search for an induced `C_4` using pairs of edges from `es`. -/
private def hasC4 (es : List (ℕ × ℕ)) : Bool :=
  es.any fun e1 => es.any fun e2 =>
    isC4 es e1.1 e1.2 e2.1 e2.2 || isC4 es e1.1 e1.2 e2.2 e2.1

/-- Reflection automorphism of `C_4` swapping `0 ↔ 1` and `2 ↔ 3`. -/
private def reflectC4 : SimpleGraph.cycleGraph 4 ↪g SimpleGraph.cycleGraph 4 where
  toFun
    | 0 => 1
    | 1 => 0
    | 2 => 3
    | 3 => 2
  inj' a b h := by fin_cases a <;> fin_cases b <;> simp_all
  map_rel_iff' {a b} := by fin_cases a <;> fin_cases b <;> decide

private theorem isC4_sound {n K : ℕ} {es : List (ℕ × ℕ)}
    (hw : GraphColoring.WellFormed (n, es, K)) {v0 v1 v2 v3 : ℕ}
    (h0 : v0 < n) (h1 : v1 < n) (h2 : v2 < n) (h3 : v3 < n)
    (hc : isC4 es v0 v1 v2 v3 = true) :
    (SimpleGraph.cycleGraph 4).IsIndContained (GraphColoring.Graph (n, es, K)) := by
  simp only [isC4, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩,
    ha01⟩, ha12⟩, ha23⟩, ha30⟩, hna02⟩, hna13⟩ := hc
  let fn : Fin 4 → Fin n
    | 0 => ⟨v0, h0⟩
    | 1 => ⟨v1, h1⟩
    | 2 => ⟨v2, h2⟩
    | 3 => ⟨v3, h3⟩
  refine ⟨⟨⟨fn, ?_⟩, ?_⟩⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [fn, Fin.ext_iff, Ne.symm]
  · intro a b
    change (GraphColoring.Graph (n, es, K)).Adj (fn a) (fn b) ↔ _
    rw [graph_adj_iff hw]
    have ha10 : adj es v1 v0 = true := by rw [adj_comm]; exact ha01
    have ha21 : adj es v2 v1 = true := by rw [adj_comm]; exact ha12
    have ha32 : adj es v3 v2 = true := by rw [adj_comm]; exact ha23
    have ha03 : adj es v0 v3 = true := by rw [adj_comm]; exact ha30
    have hna20 : adj es v2 v0 = false := by rw [adj_comm]; exact hna02
    have hna31 : adj es v3 v1 = false := by rw [adj_comm]; exact hna13
    fin_cases a <;> fin_cases b <;>
      dsimp only [fn] <;>
      simp only [adj_self_eq_false hw, ha01, ha10, ha12, ha21, ha23, ha32, ha30, ha03,
        hna02, hna20, hna13, hna31, Bool.false_eq_true, true_iff, false_iff] <;> decide

private theorem isC4_of_embedding {n K : ℕ} {es : List (ℕ × ℕ)}
    (hw : GraphColoring.WellFormed (n, es, K))
    (f : SimpleGraph.cycleGraph 4 ↪g GraphColoring.Graph (n, es, K)) :
    isC4 es (f 0).val (f 1).val (f 2).val (f 3).val = true := by
  have hne : ∀ i j : Fin 4, i ≠ j → (f i).val ≠ (f j).val := fun i j hij h =>
    hij (f.injective (Fin.ext h))
  have hadj : ∀ i j : Fin 4, (SimpleGraph.cycleGraph 4).Adj i j →
      adj es (f i).val (f j).val = true := fun i j hij =>
    (graph_adj_iff hw (f i) (f j)).mp (f.map_rel_iff.mpr hij)
  have hnadj : ∀ i j : Fin 4, ¬ (SimpleGraph.cycleGraph 4).Adj i j →
      adj es (f i).val (f j).val = false := fun i j hij => by
    rw [Bool.eq_false_iff]
    intro h
    exact hij (f.map_rel_iff.mp ((graph_adj_iff hw (f i) (f j)).mpr h))
  simp only [isC4, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne 0 1 (by decide), hne 0 2 (by decide)⟩, hne 0 3 (by decide)⟩,
    hne 1 2 (by decide)⟩, hne 1 3 (by decide)⟩, hne 2 3 (by decide)⟩,
    hadj 0 1 (by decide)⟩, hadj 1 2 (by decide)⟩, hadj 2 3 (by decide)⟩,
    hadj 3 0 (by decide)⟩, hnadj 0 2 (by decide)⟩, hnadj 1 3 (by decide)⟩

private theorem hasC4_eq_true_iff {n K : ℕ} {es : List (ℕ × ℕ)}
    (hw : GraphColoring.WellFormed (n, es, K)) :
    hasC4 es = true ↔
      (SimpleGraph.cycleGraph 4).IsIndContained (GraphColoring.Graph (n, es, K)) := by
  constructor
  · intro h
    simp only [hasC4, List.any_eq_true, Bool.or_eq_true] at h
    obtain ⟨e1, he1, e2, he2, hc | hc⟩ := h
    · exact isC4_sound hw (hw.2 e1 he1).1 (hw.2 e1 he1).2.1
        (hw.2 e2 he2).1 (hw.2 e2 he2).2.1 hc
    · exact isC4_sound hw (hw.2 e1 he1).1 (hw.2 e1 he1).2.1
        (hw.2 e2 he2).2.1 (hw.2 e2 he2).1 hc
  · rintro ⟨f⟩
    have h01 : ((f 0).val, (f 1).val) ∈ es ∨ ((f 1).val, (f 0).val) ∈ es :=
      (adj_eq_true_iff es _ _).mp ((graph_adj_iff hw _ _).mp (f.map_rel_iff.mpr (by decide)))
    obtain ⟨g, hg01⟩ : ∃ g : SimpleGraph.cycleGraph 4 ↪g GraphColoring.Graph (n, es, K),
        ((g 0).val, (g 1).val) ∈ es := by
      rcases h01 with h | h
      · exact ⟨f, h⟩
      · exact ⟨f.comp reflectC4, h⟩
    have h23 : ((g 2).val, (g 3).val) ∈ es ∨ ((g 3).val, (g 2).val) ∈ es :=
      (adj_eq_true_iff es _ _).mp ((graph_adj_iff hw _ _).mp (g.map_rel_iff.mpr (by decide)))
    have hcis := isC4_of_embedding hw g
    simp only [hasC4, List.any_eq_true, Bool.or_eq_true]
    rcases h23 with h | h
    · exact ⟨((g 0).val, (g 1).val), hg01, ((g 2).val, (g 3).val), h, Or.inl hcis⟩
    · exact ⟨((g 0).val, (g 1).val), hg01, ((g 3).val, (g 2).val), h, Or.inr hcis⟩

/-- Whether `(v0, v1, v2, v3, v4)` forms an induced `C_5` in the graph with edge list `es`. -/
private def isC5 (es : List (ℕ × ℕ)) (v0 v1 v2 v3 v4 : ℕ) : Bool :=
  !decide (v0 = v1) && !decide (v0 = v2) && !decide (v0 = v3) && !decide (v0 = v4) &&
    !decide (v1 = v2) && !decide (v1 = v3) && !decide (v1 = v4) &&
    !decide (v2 = v3) && !decide (v2 = v4) && !decide (v3 = v4) &&
    adj es v0 v1 && adj es v1 v2 && adj es v2 v3 && adj es v3 v4 && adj es v4 v0 &&
    !adj es v0 v2 && !adj es v0 v3 && !adj es v1 v3 && !adj es v1 v4 && !adj es v2 v4

/-- Search for an induced `C_5` using triples of edges from `es`. -/
private def hasC5 (es : List (ℕ × ℕ)) : Bool :=
  es.any fun e1 => es.any fun e2 => es.any fun e3 =>
    isC5 es e1.1 e1.2 e2.1 e2.2 e3.1 || isC5 es e1.1 e1.2 e2.1 e2.2 e3.2 ||
      isC5 es e1.1 e1.2 e2.2 e2.1 e3.1 || isC5 es e1.1 e1.2 e2.2 e2.1 e3.2

/-- Reflection automorphism of `C_5` swapping `0 ↔ 1`, `2 ↔ 4`, and fixing `3`. -/
private def reflectC5 : SimpleGraph.cycleGraph 5 ↪g SimpleGraph.cycleGraph 5 where
  toFun
    | 0 => 1
    | 1 => 0
    | 2 => 4
    | 3 => 3
    | 4 => 2
  inj' a b h := by fin_cases a <;> fin_cases b <;> simp_all
  map_rel_iff' {a b} := by fin_cases a <;> fin_cases b <;> decide

private theorem isC5_sound {n K : ℕ} {es : List (ℕ × ℕ)}
    (hw : GraphColoring.WellFormed (n, es, K)) {v0 v1 v2 v3 v4 : ℕ}
    (h0 : v0 < n) (h1 : v1 < n) (h2 : v2 < n) (h3 : v3 < n) (h4 : v4 < n)
    (hc : isC5 es v0 v1 v2 v3 v4 = true) :
    (SimpleGraph.cycleGraph 5).IsIndContained (GraphColoring.Graph (n, es, K)) := by
  simp only [isC5, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h04⟩, h12⟩, h13⟩, h14⟩, h23⟩, h24⟩, h34⟩,
    ha01⟩, ha12⟩, ha23⟩, ha34⟩, ha40⟩, hna02⟩, hna03⟩, hna13⟩, hna14⟩, hna24⟩ := hc
  let fn : Fin 5 → Fin n
    | 0 => ⟨v0, h0⟩
    | 1 => ⟨v1, h1⟩
    | 2 => ⟨v2, h2⟩
    | 3 => ⟨v3, h3⟩
    | 4 => ⟨v4, h4⟩
  refine ⟨⟨⟨fn, ?_⟩, ?_⟩⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [fn, Fin.ext_iff, Ne.symm]
  · intro a b
    change (GraphColoring.Graph (n, es, K)).Adj (fn a) (fn b) ↔ _
    rw [graph_adj_iff hw]
    have ha10 : adj es v1 v0 = true := by rw [adj_comm]; exact ha01
    have ha21 : adj es v2 v1 = true := by rw [adj_comm]; exact ha12
    have ha32 : adj es v3 v2 = true := by rw [adj_comm]; exact ha23
    have ha43 : adj es v4 v3 = true := by rw [adj_comm]; exact ha34
    have ha04 : adj es v0 v4 = true := by rw [adj_comm]; exact ha40
    have hna20 : adj es v2 v0 = false := by rw [adj_comm]; exact hna02
    have hna30 : adj es v3 v0 = false := by rw [adj_comm]; exact hna03
    have hna31 : adj es v3 v1 = false := by rw [adj_comm]; exact hna13
    have hna41 : adj es v4 v1 = false := by rw [adj_comm]; exact hna14
    have hna42 : adj es v4 v2 = false := by rw [adj_comm]; exact hna24
    fin_cases a <;> fin_cases b <;>
      dsimp only [fn] <;>
      simp only [adj_self_eq_false hw, ha01, ha10, ha12, ha21, ha23, ha32, ha34, ha43,
        ha40, ha04, hna02, hna20, hna03, hna30, hna13, hna31, hna14, hna41, hna24, hna42,
        Bool.false_eq_true, true_iff, false_iff] <;> decide

private theorem isC5_of_embedding {n K : ℕ} {es : List (ℕ × ℕ)}
    (hw : GraphColoring.WellFormed (n, es, K))
    (f : SimpleGraph.cycleGraph 5 ↪g GraphColoring.Graph (n, es, K)) :
    isC5 es (f 0).val (f 1).val (f 2).val (f 3).val (f 4).val = true := by
  have hne : ∀ i j : Fin 5, i ≠ j → (f i).val ≠ (f j).val := fun i j hij h =>
    hij (f.injective (Fin.ext h))
  have hadj : ∀ i j : Fin 5, (SimpleGraph.cycleGraph 5).Adj i j →
      adj es (f i).val (f j).val = true := fun i j hij =>
    (graph_adj_iff hw (f i) (f j)).mp (f.map_rel_iff.mpr hij)
  have hnadj : ∀ i j : Fin 5, ¬ (SimpleGraph.cycleGraph 5).Adj i j →
      adj es (f i).val (f j).val = false := fun i j hij => by
    rw [Bool.eq_false_iff]
    intro h
    exact hij (f.map_rel_iff.mp ((graph_adj_iff hw (f i) (f j)).mpr h))
  simp only [isC5, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne 0 1 (by decide), hne 0 2 (by decide)⟩, hne 0 3 (by decide)⟩,
    hne 0 4 (by decide)⟩, hne 1 2 (by decide)⟩, hne 1 3 (by decide)⟩, hne 1 4 (by decide)⟩,
    hne 2 3 (by decide)⟩, hne 2 4 (by decide)⟩, hne 3 4 (by decide)⟩,
    hadj 0 1 (by decide)⟩, hadj 1 2 (by decide)⟩, hadj 2 3 (by decide)⟩,
    hadj 3 4 (by decide)⟩, hadj 4 0 (by decide)⟩,
    hnadj 0 2 (by decide)⟩, hnadj 0 3 (by decide)⟩, hnadj 1 3 (by decide)⟩,
    hnadj 1 4 (by decide)⟩, hnadj 2 4 (by decide)⟩

private theorem hasC5_eq_true_iff {n K : ℕ} {es : List (ℕ × ℕ)}
    (hw : GraphColoring.WellFormed (n, es, K)) :
    hasC5 es = true ↔
      (SimpleGraph.cycleGraph 5).IsIndContained (GraphColoring.Graph (n, es, K)) := by
  constructor
  · intro h
    simp only [hasC5, List.any_eq_true, Bool.or_eq_true] at h
    obtain ⟨e1, he1, e2, he2, e3, he3, ((hc | hc) | hc) | hc⟩ := h
    · exact isC5_sound hw (hw.2 e1 he1).1 (hw.2 e1 he1).2.1
        (hw.2 e2 he2).1 (hw.2 e2 he2).2.1 (hw.2 e3 he3).1 hc
    · exact isC5_sound hw (hw.2 e1 he1).1 (hw.2 e1 he1).2.1
        (hw.2 e2 he2).1 (hw.2 e2 he2).2.1 (hw.2 e3 he3).2.1 hc
    · exact isC5_sound hw (hw.2 e1 he1).1 (hw.2 e1 he1).2.1
        (hw.2 e2 he2).2.1 (hw.2 e2 he2).1 (hw.2 e3 he3).1 hc
    · exact isC5_sound hw (hw.2 e1 he1).1 (hw.2 e1 he1).2.1
        (hw.2 e2 he2).2.1 (hw.2 e2 he2).1 (hw.2 e3 he3).2.1 hc
  · rintro ⟨f⟩
    have h01 : ((f 0).val, (f 1).val) ∈ es ∨ ((f 1).val, (f 0).val) ∈ es :=
      (adj_eq_true_iff es _ _).mp ((graph_adj_iff hw _ _).mp (f.map_rel_iff.mpr (by decide)))
    obtain ⟨g, hg01⟩ : ∃ g : SimpleGraph.cycleGraph 5 ↪g GraphColoring.Graph (n, es, K),
        ((g 0).val, (g 1).val) ∈ es := by
      rcases h01 with h | h
      · exact ⟨f, h⟩
      · exact ⟨f.comp reflectC5, h⟩
    have h23 : ((g 2).val, (g 3).val) ∈ es ∨ ((g 3).val, (g 2).val) ∈ es :=
      (adj_eq_true_iff es _ _).mp ((graph_adj_iff hw _ _).mp (g.map_rel_iff.mpr (by decide)))
    have h40 : ((g 4).val, (g 0).val) ∈ es ∨ ((g 0).val, (g 4).val) ∈ es :=
      (adj_eq_true_iff es _ _).mp ((graph_adj_iff hw _ _).mp (g.map_rel_iff.mpr (by decide)))
    have hcis := isC5_of_embedding hw g
    simp only [hasC5, List.any_eq_true, Bool.or_eq_true]
    rcases h23 with h2 | h2 <;> rcases h40 with h4 | h4
    · exact ⟨((g 0).val, (g 1).val), hg01, ((g 2).val, (g 3).val), h2,
        ((g 4).val, (g 0).val), h4, Or.inl (Or.inl (Or.inl hcis))⟩
    · exact ⟨((g 0).val, (g 1).val), hg01, ((g 2).val, (g 3).val), h2,
        ((g 0).val, (g 4).val), h4, Or.inl (Or.inl (Or.inr hcis))⟩
    · exact ⟨((g 0).val, (g 1).val), hg01, ((g 3).val, (g 2).val), h2,
        ((g 4).val, (g 0).val), h4, Or.inl (Or.inr hcis)⟩
    · exact ⟨((g 0).val, (g 1).val), hg01, ((g 3).val, (g 2).val), h2,
        ((g 0).val, (g 4).val), h4, Or.inr hcis⟩

/-! ### Raw bitstring induced-cycle checks and polynomial-time computability -/

private def edgeMatchesRaw (ab e : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame ab)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame ab))) ||
  (decide (decodeNat (firstFrame e) = decodeNat (afterFrame ab)) &&
    decide (decodeNat (afterFrame e) = decodeNat (firstFrame ab)))

private def adjRaw (E a b : List Bool) : Bool :=
  anyF edgeMatchesRaw (delimit a ++ b) E

private def isC4Raw (E v0 v1 v2 v3 : List Bool) : Bool :=
  !decide (decodeNat v0 = decodeNat v1) && !decide (decodeNat v0 = decodeNat v2) &&
    !decide (decodeNat v0 = decodeNat v3) && !decide (decodeNat v1 = decodeNat v2) &&
    !decide (decodeNat v1 = decodeNat v3) && !decide (decodeNat v2 = decodeNat v3) &&
    adjRaw E v0 v1 && adjRaw E v1 v2 && adjRaw E v2 v3 && adjRaw E v3 v0 &&
    !adjRaw E v0 v2 && !adjRaw E v1 v3

private def hasC4InnerRaw (c e2 : List Bool) : Bool :=
  let E := firstFrame c
  let e1 := afterFrame c
  isC4Raw E (firstFrame e1) (afterFrame e1) (firstFrame e2) (afterFrame e2) ||
    isC4Raw E (firstFrame e1) (afterFrame e1) (afterFrame e2) (firstFrame e2)

private def hasC4OuterRaw (E e1 : List Bool) : Bool :=
  anyF hasC4InnerRaw (delimit E ++ e1) E

private def hasC4Raw (E : List Bool) : Bool :=
  anyF hasC4OuterRaw E E

private def isC5Raw (E v0 v1 v2 v3 v4 : List Bool) : Bool :=
  !decide (decodeNat v0 = decodeNat v1) && !decide (decodeNat v0 = decodeNat v2) &&
    !decide (decodeNat v0 = decodeNat v3) && !decide (decodeNat v0 = decodeNat v4) &&
    !decide (decodeNat v1 = decodeNat v2) && !decide (decodeNat v1 = decodeNat v3) &&
    !decide (decodeNat v1 = decodeNat v4) && !decide (decodeNat v2 = decodeNat v3) &&
    !decide (decodeNat v2 = decodeNat v4) && !decide (decodeNat v3 = decodeNat v4) &&
    adjRaw E v0 v1 && adjRaw E v1 v2 && adjRaw E v2 v3 && adjRaw E v3 v4 && adjRaw E v4 v0 &&
    !adjRaw E v0 v2 && !adjRaw E v0 v3 && !adjRaw E v1 v3 && !adjRaw E v1 v4 && !adjRaw E v2 v4

private def hasC5Step3Raw (c e3 : List Bool) : Bool :=
  let E := firstFrame c
  let e1 := firstFrame (afterFrame c)
  let e2 := afterFrame (afterFrame c)
  isC5Raw E (firstFrame e1) (afterFrame e1) (firstFrame e2) (afterFrame e2) (firstFrame e3) ||
    isC5Raw E (firstFrame e1) (afterFrame e1) (firstFrame e2) (afterFrame e2) (afterFrame e3) ||
    isC5Raw E (firstFrame e1) (afterFrame e1) (afterFrame e2) (firstFrame e2) (firstFrame e3) ||
    isC5Raw E (firstFrame e1) (afterFrame e1) (afterFrame e2) (firstFrame e2) (afterFrame e3)

private def hasC5Step2Raw (c e2 : List Bool) : Bool :=
  anyF hasC5Step3Raw (delimit (firstFrame c) ++ (delimit (afterFrame c) ++ e2)) (firstFrame c)

private def hasC5Step1Raw (E e1 : List Bool) : Bool :=
  anyF hasC5Step2Raw (delimit E ++ e1) E

private def hasC5Raw (E : List Bool) : Bool :=
  anyF hasC5Step1Raw E E

/-- Test on a raw bitstring whether its second field encodes an edge list with no induced `C_4`
and no induced `C_5`. -/
private def c4c5FreeTest (x : List Bool) : Bool :=
  !(hasC4Raw (firstFrame (afterFrame x)) || hasC5Raw (firstFrame (afterFrame x)))

private theorem adjRaw_eq {E : List Bool} {es : List (ℕ × ℕ)}
    (hE : bitDecode (α := List (ℕ × ℕ)) E = some es) (a b : List Bool) :
    adjRaw E a b = adj es (decodeNat a) (decodeNat b) := by
  simp only [adjRaw, adj]
  rw [anyF_decode hE]
  intro e p he
  obtain ⟨h1, h2⟩ := decode_pair_fields he
  simp only [edgeMatchesRaw, firstFrame_delimit, afterFrame_delimit,
    Option.some.inj h1, Option.some.inj h2]

private theorem isC4Raw_eq {E : List Bool} {es : List (ℕ × ℕ)}
    (hE : bitDecode (α := List (ℕ × ℕ)) E = some es) (v0 v1 v2 v3 : List Bool) :
    isC4Raw E v0 v1 v2 v3 =
      isC4 es (decodeNat v0) (decodeNat v1) (decodeNat v2) (decodeNat v3) := by
  simp only [isC4Raw, isC4, adjRaw_eq hE]

private theorem hasC4Raw_eq {E : List Bool} {es : List (ℕ × ℕ)}
    (hE : bitDecode (α := List (ℕ × ℕ)) E = some es) :
    hasC4Raw E = hasC4 es := by
  simp only [hasC4Raw, hasC4]
  rw [anyF_decode hE]
  intro e1 p1 h1
  obtain ⟨h1a, h1b⟩ := decode_pair_fields h1
  simp only [hasC4OuterRaw]
  rw [anyF_decode hE]
  intro e2 p2 h2
  obtain ⟨h2a, h2b⟩ := decode_pair_fields h2
  simp only [hasC4InnerRaw, firstFrame_delimit, afterFrame_delimit, isC4Raw_eq hE,
    Option.some.inj h1a, Option.some.inj h1b, Option.some.inj h2a, Option.some.inj h2b]

private theorem isC5Raw_eq {E : List Bool} {es : List (ℕ × ℕ)}
    (hE : bitDecode (α := List (ℕ × ℕ)) E = some es) (v0 v1 v2 v3 v4 : List Bool) :
    isC5Raw E v0 v1 v2 v3 v4 =
      isC5 es (decodeNat v0) (decodeNat v1) (decodeNat v2) (decodeNat v3) (decodeNat v4) := by
  simp only [isC5Raw, isC5, adjRaw_eq hE]

private theorem hasC5Raw_eq {E : List Bool} {es : List (ℕ × ℕ)}
    (hE : bitDecode (α := List (ℕ × ℕ)) E = some es) :
    hasC5Raw E = hasC5 es := by
  simp only [hasC5Raw, hasC5]
  rw [anyF_decode hE]
  intro e1 p1 h1
  obtain ⟨h1a, h1b⟩ := decode_pair_fields h1
  simp only [hasC5Step1Raw]
  rw [anyF_decode hE]
  intro e2 p2 h2
  obtain ⟨h2a, h2b⟩ := decode_pair_fields h2
  simp only [hasC5Step2Raw, firstFrame_delimit, afterFrame_delimit]
  rw [anyF_decode hE]
  intro e3 p3 h3
  obtain ⟨h3a, h3b⟩ := decode_pair_fields h3
  simp only [hasC5Step3Raw, firstFrame_delimit, afterFrame_delimit, isC5Raw_eq hE,
    Option.some.inj h1a, Option.some.inj h1b, Option.some.inj h2a, Option.some.inj h2b,
    Option.some.inj h3a, Option.some.inj h3b]

private theorem polyEdgeMatchesRaw :
    IsPolyTime fun s => edgeMatchesRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.or
    (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA)))
    (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA)) (polyNatEq (hA.comp hA) (hF.comp hF)))

private theorem polyAdjRaw {E a b : List Bool → List Bool}
    (hE : IsPolyTime E) (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => adjRaw (E s) (a s) (b s) :=
  polyAnyF polyEdgeMatchesRaw (polyPack ha hb) hE

private theorem polyIsC4Raw {E v0 v1 v2 v3 : List Bool → List Bool}
    (hE : IsPolyTime E) (h0 : IsPolyTime v0) (h1 : IsPolyTime v1)
    (h2 : IsPolyTime v2) (h3 : IsPolyTime v3) :
    IsPolyTime fun s => isC4Raw (E s) (v0 s) (v1 s) (v2 s) (v3 s) := by
  have d01 := polyNotB (polyNatEq h0 h1)
  have d02 := polyNotB (polyNatEq h0 h2)
  have d03 := polyNotB (polyNatEq h0 h3)
  have d12 := polyNotB (polyNatEq h1 h2)
  have d13 := polyNotB (polyNatEq h1 h3)
  have d23 := polyNotB (polyNatEq h2 h3)
  have a01 := polyAdjRaw hE h0 h1
  have a12 := polyAdjRaw hE h1 h2
  have a23 := polyAdjRaw hE h2 h3
  have a30 := polyAdjRaw hE h3 h0
  have na02 := polyNotB (polyAdjRaw hE h0 h2)
  have na13 := polyNotB (polyAdjRaw hE h1 h3)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and d01 d02) d03) d12) d13) d23) a01) a12) a23) a30) na02) na13

private theorem polyHasC4Raw {E : List Bool → List Bool} (hE : IsPolyTime E) :
    IsPolyTime fun s => hasC4Raw (E s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hInner : IsPolyTime fun s => hasC4InnerRaw (firstFrame s) (afterFrame s) := by
    have hE' := hF.comp hF
    have he1 := hF.comp hA
    exact combine Bool.or
      (polyIsC4Raw hE' (he1.comp hF) (he1.comp hA) (hA.comp hF) (hA.comp hA))
      (polyIsC4Raw hE' (he1.comp hF) (he1.comp hA) (hA.comp hA) (hA.comp hF))
  have hOuter : IsPolyTime fun s => hasC4OuterRaw (firstFrame s) (afterFrame s) :=
    polyAnyF hInner (polyPack hF hA) hF
  exact polyAnyF hOuter hE hE

private theorem polyIsC5Raw {E v0 v1 v2 v3 v4 : List Bool → List Bool}
    (hE : IsPolyTime E) (h0 : IsPolyTime v0) (h1 : IsPolyTime v1)
    (h2 : IsPolyTime v2) (h3 : IsPolyTime v3) (h4 : IsPolyTime v4) :
    IsPolyTime fun s => isC5Raw (E s) (v0 s) (v1 s) (v2 s) (v3 s) (v4 s) := by
  have d01 := polyNotB (polyNatEq h0 h1)
  have d02 := polyNotB (polyNatEq h0 h2)
  have d03 := polyNotB (polyNatEq h0 h3)
  have d04 := polyNotB (polyNatEq h0 h4)
  have d12 := polyNotB (polyNatEq h1 h2)
  have d13 := polyNotB (polyNatEq h1 h3)
  have d14 := polyNotB (polyNatEq h1 h4)
  have d23 := polyNotB (polyNatEq h2 h3)
  have d24 := polyNotB (polyNatEq h2 h4)
  have d34 := polyNotB (polyNatEq h3 h4)
  have a01 := polyAdjRaw hE h0 h1
  have a12 := polyAdjRaw hE h1 h2
  have a23 := polyAdjRaw hE h2 h3
  have a34 := polyAdjRaw hE h3 h4
  have a40 := polyAdjRaw hE h4 h0
  have na02 := polyNotB (polyAdjRaw hE h0 h2)
  have na03 := polyNotB (polyAdjRaw hE h0 h3)
  have na13 := polyNotB (polyAdjRaw hE h1 h3)
  have na14 := polyNotB (polyAdjRaw hE h1 h4)
  have na24 := polyNotB (polyAdjRaw hE h2 h4)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
        (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
          d01 d02) d03) d04) d12) d13) d14) d23) d24) d34)
        a01) a12) a23) a34) a40) na02) na03) na13) na14) na24

private theorem polyHasC5Raw {E : List Bool → List Bool} (hE : IsPolyTime E) :
    IsPolyTime fun s => hasC5Raw (E s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hStep3 : IsPolyTime fun s => hasC5Step3Raw (firstFrame s) (afterFrame s) := by
    have hE' := hF.comp hF
    have he1 := (hF.comp hA).comp hF
    have he2 := (hF.comp hA).comp hA
    exact combine Bool.or (combine Bool.or (combine Bool.or
      (polyIsC5Raw hE' (he1.comp hF) (he1.comp hA) (he2.comp hF) (he2.comp hA) (hA.comp hF))
      (polyIsC5Raw hE' (he1.comp hF) (he1.comp hA) (he2.comp hF) (he2.comp hA) (hA.comp hA)))
      (polyIsC5Raw hE' (he1.comp hF) (he1.comp hA) (he2.comp hA) (he2.comp hF) (hA.comp hF)))
      (polyIsC5Raw hE' (he1.comp hF) (he1.comp hA) (he2.comp hA) (he2.comp hF) (hA.comp hA))
  have hStep2 : IsPolyTime fun s => hasC5Step2Raw (firstFrame s) (afterFrame s) :=
    polyAnyF hStep3 (polyPack (hF.comp hF) (polyPack (hF.comp hA) hA)) (hF.comp hF)
  have hStep1 : IsPolyTime fun s => hasC5Step1Raw (firstFrame s) (afterFrame s) :=
    polyAnyF hStep2 (polyPack hF hA) hF
  exact polyAnyF hStep1 hE hE

private theorem isPolyTime_c4c5FreeTest : IsPolyTime c4c5FreeTest := by
  have hE : IsPolyTime fun x => firstFrame (afterFrame x) := polyAfterFrame.comp polyFirstFrame
  exact polyNotB (combine Bool.or (polyHasC4Raw hE) (polyHasC5Raw hE))

/-! ### Membership in NP -/

private theorem threeColorabilityC4C5FreeDec_eq (x : List Bool) :
    threeColorabilityC4C5FreeDec x =
      (FixedKColorability.fixedKColorabilityDec 3 x && c4c5FreeTest x) := by
  classical
  delta threeColorabilityC4C5FreeDec FixedKColorability.fixedKColorabilityDec
  cases hd : bitDecode (α := GraphColoringInstance) x with
  | none => rfl
  | some i =>
    obtain ⟨n, es, K⟩ := i
    obtain ⟨-, hr⟩ := decode_pair_fields hd
    obtain ⟨hE, -⟩ := decode_pair_fields hr
    simp only [c4c5FreeTest, hasC4Raw_eq hE, hasC5Raw_eq hE]
    by_cases hwf : GraphColoring.WellFormed (n, es, K)
    · rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
        Bool.not_eq_true', Bool.or_eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff,
        ne_eq, ne_eq, hasC4_eq_true_iff hwf, hasC5_eq_true_iff hwf,
        WellFormed, ChromaticNumberHFreeGraphs.WellFormed, FixedKColorability.WellFormed]
      constructor
      · rintro ⟨⟨⟨h1, -, h4⟩, h5, h3⟩, hf⟩
        exact ⟨⟨⟨h1, h3⟩, hf⟩, h4, h5⟩
      · rintro ⟨⟨⟨h1, h3⟩, hf⟩, h4, h5⟩
        exact ⟨⟨⟨h1, by omega, h4⟩, h5, h3⟩, hf⟩
    · have hl : ¬ (WellFormed (n, es, K) ∧ GraphColoring.GraphColoringFeasible (n, es, K)) :=
        fun h => hwf h.1.1.1
      have hr' : ¬ (FixedKColorability.WellFormed 3 (n, es, K) ∧
          GraphColoring.GraphColoringFeasible (n, es, K)) :=
        fun h => hwf h.1.1
      simp [hl, hr']

/-- **3-COLORABILITY OF (C4,C5)-FREE GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem threeColorabilityC4C5Free_mem_NP :
    threeColorabilityC4C5FreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, R, hR, hiff⟩ := FixedKColorability.fixedKColorabilityDec_mem_NP 3
  refine ⟨p, fun q => R q && c4c5FreeTest q.1,
    polyCombinePair hR (isPolyTime_fst.comp isPolyTime_c4c5FreeTest), fun x => ?_⟩
  rw [threeColorabilityC4C5FreeDec_eq, Bool.and_eq_true, hiff x]
  constructor
  · rintro ⟨⟨w, hw, hRw⟩, hc⟩
    exact ⟨w, hw, by simp [hRw, hc]⟩
  · rintro ⟨w, hw, h⟩
    rw [Bool.and_eq_true] at h
    exact ⟨⟨w, hw, h.1⟩, h.2⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC4C5Free
