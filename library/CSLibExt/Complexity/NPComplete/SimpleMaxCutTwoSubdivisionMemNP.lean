/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutTwoSubdivisionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith

/-!
# SIMPLE MAX CUT on 2-subdivision graphs belongs to NP

This module proves `simpleMaxCutTwoSubdivision_mem_NP`. The verifier and its proofs are derived
here.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTwoSubdivision

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MaxCut (MaxCutInstance MaxCutFeasible)
open MinimumCutLinearArrangementTwoSubdivisionPlanar (IsTwoSubdivision twoSubdivisionEdges)
open Cslib.Complexity.Karp (edgeGraph)
open GraphColoring.Verification (ok)
open MaximumLeafSpanningTree (ascending ascending_iff)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded certificates -/

-- Certificate: `(C, T, W, P)`. `C` is a GRAPH COLORING certificate for `(n, E, n)` (the edge
-- list is simple), `T` lists `K` edges of `E` and `W` is a GRAPH COLORING certificate for
-- `(n, T, 2)`, so the two colour classes cut every edge of `T`. Each row `(x, y, a, b)` of `P`
-- is the path `a - x - y - b` replacing one edge `ab` of the subdivided graph; the rows are in
-- increasing order of `x`, and the paths' edges are exactly the edges of `E`.
private abbrev Pairs := List (ℕ × ℕ)
private abbrev Row := ℕ × ℕ × ℕ × ℕ
private abbrev Cert := Pairs × Pairs × Pairs × List Row

-- `u` and `v` are joined by an edge of `E`, in either orientation.
private def joined (E : Pairs) (u v : ℕ) : Bool := decide ((u, v) ∈ E) || decide ((v, u) ∈ E)

-- The edge `e` joins `u` and `v`, in either orientation.
private def same (e : ℕ × ℕ) (u v : ℕ) : Bool := decide (e = (u, v)) || decide (e = (v, u))

private def pathIn (E : Pairs) (r : Row) : Bool :=
  joined E r.2.2.1 r.1 && joined E r.1 r.2.1 && joined E r.2.1 r.2.2.2

private def onPath (e : ℕ × ℕ) (r : Row) : Bool :=
  same e r.2.2.1 r.1 || same e r.1 r.2.1 || same e r.2.1 r.2.2.2

-- The middle vertices of `r` are not the middle or end vertices of `s`, two rows sharing a
-- middle vertex or both ends are equal, and the ends of `r` and `s` are not swapped.
private def apart (r s : Row) : Bool :=
  !decide (r.1 = s.2.1) && !decide (r.1 = s.2.2.1) && !decide (r.1 = s.2.2.2) &&
    !decide (r.2.1 = s.2.2.1) && !decide (r.2.1 = s.2.2.2) &&
    (!decide (r.2.1 = s.2.1) || decide (r = s)) &&
    (!(decide (r.2.2.1 = s.2.2.1) && decide (r.2.2.2 = s.2.2.2)) || decide (r = s)) &&
    !(decide (r.2.2.1 = s.2.2.2) && decide (r.2.2.2 = s.2.2.1))

private def check (i : MaxCutInstance) (c : Cert) : Bool :=
  ok i.1 i.1 i.2.1 c.1 && decide (0 < i.2.2) && ok i.1 2 c.2.1 c.2.2.1 &&
    decide (c.2.1.length = i.2.2) && c.2.1.all (fun e => decide (e ∈ i.2.1)) &&
    (c.2.2.2.isEmpty || ascending (·.1) c.2.2.2 (i.1, 0, 0, 0)) &&
    c.2.2.2.all (pathIn i.2.1) && i.2.1.all (fun e => c.2.2.2.any (onPath e)) &&
    c.2.2.2.all fun r => c.2.2.2.all (apart r)

-- The edges of the 2-subdivision, edge by edge of `es`.
private theorem mem_twoSubdivisionEdges {m : ℕ} {es : List (ℕ × ℕ)} {p : ℕ × ℕ} :
    p ∈ twoSubdivisionEdges m es ↔ ∃ (j : ℕ) (h : j < es.length),
      p = (es[j].1, m + 2 * j) ∨ p = (m + 2 * j, m + 2 * j + 1) ∨
        p = (m + 2 * j + 1, es[j].2) := by
  unfold twoSubdivisionEdges
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Prod.exists,
    List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨a, b, j, hj, hp⟩
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hj
    refine ⟨j, hlt, ?_⟩
    rw [heq]
    exact hp
  · rintro ⟨j, hj, hp⟩
    exact ⟨es[j].1, es[j].2, j, List.getElem?_eq_getElem hj, hp⟩

private theorem adj_iff {n : ℕ} {E : Pairs} {u v : Fin n} :
    (edgeGraph n E).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E) := by
  simp [edgeGraph, SimpleGraph.fromRel_adj]

/-! ### The cut -/

private theorem cut_sound {n K : ℕ} {E T W : Pairs} (hE : E.Nodup) (hT : ok n 2 T W = true)
    (hsub : ∀ e ∈ T, e ∈ E) (hK : T.length = K) : MaxCutFeasible (n, E, K) := by
  classical
  obtain ⟨⟨hTn, hTw⟩, ⟨col⟩⟩ := GraphColoring.Verification.sound hT
  let S : Finset ℕ := (Finset.univ.filter fun v : Fin n => col v = 0).map Fin.valEmbedding
  have hS {v : ℕ} (hv : v < n) : v ∈ S ↔ col ⟨v, hv⟩ = 0 := by
    simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    exact ⟨fun ⟨w, hw, h⟩ => by rwa [show (⟨v, hv⟩ : Fin n) = w from Fin.ext h.symm],
      fun h => ⟨_, h, rfl⟩⟩
  refine ⟨S, fun v hv => ?_, E.filter (fun e => decide (e ∈ T)), List.filter_sublist, ?_,
    fun e he => ?_⟩
  · obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp hv
    exact w.isLt
  · have hp : (E.filter fun e => decide (e ∈ T)).Perm T :=
      (List.perm_ext_iff_of_nodup (hE.filter _) hTn).mpr fun e => by
        simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨hsub e h, h⟩⟩
    rw [hp.length_eq, hK]
  · have heT : e ∈ T := by simpa using (List.mem_filter.mp he).2
    obtain ⟨h₁, h₂, hne, -⟩ := hTw e heT
    have hadj : (edgeGraph n T).Adj ⟨e.1, h₁⟩ ⟨e.2, h₂⟩ :=
      adj_iff.mpr ⟨fun h => hne (congrArg Fin.val h), .inl heT⟩
    have hc := col.valid hadj
    rw [hS h₁, hS h₂]
    have key : ∀ c₁ c₂ : Fin 2, c₁ ≠ c₂ → (c₁ = 0 ∧ ¬c₂ = 0) ∨ (¬c₁ = 0 ∧ c₂ = 0) := by decide
    exact key _ _ hc

private theorem cut_complete {n K : ℕ} {E : Pairs} (hw : MaxCut.WellFormed (n, E, K))
    (hf : MaxCutFeasible (n, E, K)) :
    ∃ T W : Pairs, ok n 2 T W = true ∧ T.length = K ∧ T.Sublist E ∧
      W.length = T.length ∧ ∀ c ∈ W, c.1 < 2 * T.length ∧ c.2 < 2 * T.length := by
  classical
  obtain ⟨S, -, cut, hsub, hK, hcross⟩ := hf
  obtain ⟨hnd, hwf⟩ := hw
  let T := cut.take K
  have hTE : T.Sublist E := (List.take_sublist _ _).trans hsub
  have hTw : GraphColoring.WellFormed (n, T, 2) :=
    ⟨hTE.nodup hnd, fun e he => by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hwf e (hTE.subset he)
      exact ⟨h₁, h₂, h₃, fun h => h₄ (hTE.subset h)⟩⟩
  have hcol : GraphColoring.GraphColoringFeasible (n, T, 2) := by
    refine ⟨SimpleGraph.Coloring.mk (fun v => if v.val ∈ S then 0 else 1) ?_⟩
    intro u v huv
    obtain ⟨-, he⟩ := adj_iff.mp huv
    have hc : ∀ e ∈ T, (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S) :=
      fun e he => hcross e ((List.take_sublist _ _).subset he)
    rcases he with he | he <;> rcases hc _ he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp_all
  obtain ⟨W, hW, hWl, hWb⟩ := GraphColoring.Verification.complete hTw hcol
  exact ⟨T, W, hW, by simp [T, hK], hTE, hWl, hWb⟩

/-! ### The 2-subdivision: soundness -/

-- The three edges `a - x`, `x - y`, `y - b` of the path of a row, as ordered pairs.
private def PP (r : Row) (u v : ℕ) : Prop :=
  (u = r.2.2.1 ∧ v = r.1) ∨ (u = r.1 ∧ v = r.2.1) ∨ (u = r.2.1 ∧ v = r.2.2.2)

private theorem joined_iff {E : Pairs} {u v : ℕ} :
    joined E u v = true ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by
  simp [joined]

private theorem pathIn_iff {E : Pairs} {r : Row} :
    pathIn E r = true ↔ ∀ u v, PP r u v → (u, v) ∈ E ∨ (v, u) ∈ E := by
  simp only [pathIn, Bool.and_eq_true, joined_iff, PP]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩ u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [h₁, h₂, h₃]
  · intro h
    exact ⟨⟨h _ _ (.inl ⟨rfl, rfl⟩), h _ _ (.inr (.inl ⟨rfl, rfl⟩))⟩,
      h _ _ (.inr (.inr ⟨rfl, rfl⟩))⟩

private theorem onPath_iff {e : ℕ × ℕ} {r : Row} :
    onPath e r = true ↔ PP r e.1 e.2 ∨ PP r e.2 e.1 := by
  obtain ⟨u, v⟩ := e
  simp only [onPath, same, Bool.or_eq_true, decide_eq_true_eq, Prod.mk.injEq, PP]
  tauto

private theorem apart_iff {r s : Row} :
    apart r s = true ↔ r.1 ≠ s.2.1 ∧ r.1 ≠ s.2.2.1 ∧ r.1 ≠ s.2.2.2 ∧ r.2.1 ≠ s.2.2.1 ∧
      r.2.1 ≠ s.2.2.2 ∧ (r.2.1 = s.2.1 → r = s) ∧
      (r.2.2.1 = s.2.2.1 → r.2.2.2 = s.2.2.2 → r = s) ∧
      ¬(r.2.2.1 = s.2.2.2 ∧ r.2.2.2 = s.2.2.1) := by
  simp only [apart, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_false_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩, h₈⟩
    refine ⟨h₁, h₂, h₃, h₄, h₅, fun h => h₆.resolve_left (not_not.mpr h),
      fun h h' => h₇.resolve_left (by simp [h, h']), fun ⟨h, h'⟩ => ?_⟩
    rcases h₈ with h₈ | h₈ <;> simp_all
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
    refine ⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, ?_⟩, ?_⟩, ?_⟩
    · by_cases h : r.2.1 = s.2.1
      · exact .inr (h₆ h)
      · exact .inl h
    · by_cases h : r.2.2.1 = s.2.2.1 ∧ r.2.2.2 = s.2.2.2
      · exact .inr (h₇ h.1 h.2)
      · left
        exact not_and_or.mp h
    · by_cases h : r.2.2.1 = s.2.2.2
      · exact .inr fun h' => h₈ ⟨h, h'⟩
      · exact .inl h

private theorem subdivision_sound {n : ℕ} {E : Pairs} {P : List Row}
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (hkeys : (P.map (·.1)).Pairwise (· < ·))
    (hpath : ∀ r ∈ P, pathIn E r = true) (hcov : ∀ e ∈ E, ∃ r ∈ P, onPath e r = true)
    (hap : ∀ r ∈ P, ∀ s ∈ P, apart r s = true) : IsTwoSubdivision (edgeGraph n E) := by
  classical
  have ap := fun r hr s hs => apart_iff.mp (hap r hr s hs)
  have pin := fun r hr => pathIn_iff.mp (hpath r hr)
  -- Every vertex of a row is a vertex of the graph.
  have pb : ∀ r ∈ P, ∀ u v, PP r u v → u < n ∧ v < n := fun r hr u v h => by
    rcases pin r hr u v h with h | h
    · exact hE _ h
    · exact (hE _ h).symm
  have rb : ∀ r ∈ P, r.1 < n ∧ r.2.1 < n ∧ r.2.2.1 < n ∧ r.2.2.2 < n := fun r hr =>
    ⟨(pb r hr _ _ (.inl ⟨rfl, rfl⟩)).2, (pb r hr _ _ (.inr (.inl ⟨rfl, rfl⟩))).2,
      (pb r hr _ _ (.inl ⟨rfl, rfl⟩)).1, (pb r hr _ _ (.inr (.inr ⟨rfl, rfl⟩))).2⟩
  set k := P.length with hk
  let R (j : Fin k) : Row := P[j.val]
  have Rmem (j : Fin k) : R j ∈ P := List.getElem_mem _
  have mem_R {r : Row} (hr : r ∈ P) : ∃ j, R j = r := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    exact ⟨⟨i, hi⟩, rfl⟩
  have hnd : (P.map (·.1)).Nodup := hkeys.imp ne_of_lt
  have xinj (i j : Fin k) (h : (R i).1 = (R j).1) : i = j := by
    have := (List.Nodup.getElem_inj_iff hnd (i := i.val) (j := j.val)
      (hi := by rw [List.length_map]; exact i.isLt)
      (hj := by rw [List.length_map]; exact j.isLt)).mp (by simpa [R] using h)
    exact Fin.ext this
  -- The middle vertices, and the slots `m + 2j`, `m + 2j + 1` they go to.
  let ex (p : Fin k × Fin 2) : Fin n :=
    if p.2 = 0 then ⟨(R p.1).1, (rb _ (Rmem _)).1⟩ else ⟨(R p.1).2.1, (rb _ (Rmem _)).2.1⟩
  have hex : Function.Injective ex := by
    rintro ⟨i, c⟩ ⟨j, d⟩ h
    have hc := c.isLt
    have hd := d.isLt
    have aij := ap _ (Rmem i) _ (Rmem j)
    have aji := ap _ (Rmem j) _ (Rmem i)
    match c, d with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      simp only [ex, Fin.zero_eta, ite_true, Fin.mk.injEq] at h
      rw [xinj i j h]
    | ⟨0, _⟩, ⟨1, _⟩ =>
      simp only [ex, Fin.zero_eta, ite_true, Fin.mk_one, one_ne_zero, ite_false,
        Fin.mk.injEq] at h
      exact absurd h aij.1
    | ⟨1, _⟩, ⟨0, _⟩ =>
      simp only [ex, Fin.zero_eta, ite_true, Fin.mk_one, one_ne_zero, ite_false,
        Fin.mk.injEq] at h
      exact absurd h.symm aji.1
    | ⟨1, _⟩, ⟨1, _⟩ =>
      simp only [ex, Fin.mk_one, one_ne_zero, ite_false, Fin.mk.injEq] at h
      rw [xinj i j (congrArg (·.1) (aij.2.2.2.2.2.1 h))]
  have h2k : 2 * k ≤ n := by
    simpa [Fintype.card_prod, mul_comm] using Fintype.card_le_of_injective ex hex
  set m := n - 2 * k with hm
  let t (p : Fin k × Fin 2) : Fin n := ⟨m + 2 * p.1.val + p.2.val, by omega⟩
  have ht : Function.Injective t := by
    rintro ⟨i, c⟩ ⟨j, d⟩ h
    have := c.isLt
    have := d.isLt
    simp only [t, Fin.mk.injEq] at h
    ext <;> simp <;> omega
  let e : {v // v ∈ Set.range ex} ≃ {v // v ∈ Set.range t} :=
    (Equiv.ofInjective ex hex).symm.trans (Equiv.ofInjective t ht)
  let σ := e.extendSubtype
  have hσex (p : Fin k × Fin 2) : σ (ex p) = t p := by
    rw [Equiv.extendSubtype_apply_of_mem e _ ⟨p, rfl⟩]
    simp [e]
  have hσlow (v : Fin n) (hv : v ∉ Set.range ex) : (σ v).val < m := by
    by_contra hge
    have hge' : m ≤ (e.extendSubtype v).val := not_lt.mp hge
    apply Equiv.extendSubtype_not_mem e v hv
    have hlt := (e.extendSubtype v).isLt
    refine ⟨(⟨((e.extendSubtype v).val - m) / 2, by omega⟩,
      ⟨((e.extendSubtype v).val - m) % 2, by omega⟩), ?_⟩
    ext
    simp only [t]
    omega
  have hσx (j : Fin k) : (σ ⟨(R j).1, (rb _ (Rmem j)).1⟩).val = m + 2 * j.val := by
    have := congrArg Fin.val (hσex (j, 0))
    simpa [ex, t] using this
  have hσy (j : Fin k) : (σ ⟨(R j).2.1, (rb _ (Rmem j)).2.1⟩).val = m + 2 * j.val + 1 := by
    have := congrArg Fin.val (hσex (j, 1))
    simpa [ex, t] using this
  -- End vertices are not middle vertices.
  have endsOut (j : Fin k) (v : Fin n) (hv : v.val = (R j).2.2.1 ∨ v.val = (R j).2.2.2) :
      v ∉ Set.range ex := by
    rintro ⟨⟨i, c⟩, rfl⟩
    have aij := ap _ (Rmem i) _ (Rmem j)
    have hc := c.isLt
    match c with
    | ⟨0, _⟩ =>
      simp only [ex, Fin.zero_eta, ite_true] at hv
      rcases hv with hv | hv
      exacts [aij.2.1 hv, aij.2.2.1 hv]
    | ⟨1, _⟩ =>
      simp only [ex, Fin.mk_one, one_ne_zero, ite_false] at hv
      rcases hv with hv | hv
      exacts [aij.2.2.2.1 hv, aij.2.2.2.2.1 hv]
  let lab (v : ℕ) : ℕ := if h : v < n then (σ ⟨v, h⟩).val else 0
  have lab_eq {v : ℕ} (h : v < n) : lab v = (σ ⟨v, h⟩).val := by simp [lab, h]
  have lab_inj {u v : ℕ} (hu : u < n) (hv : v < n) (h : lab u = lab v) : u = v := by
    rw [lab_eq hu, lab_eq hv] at h
    exact congrArg Fin.val (σ.injective (Fin.ext h))
  have labA (j : Fin k) : lab (R j).2.2.1 < m := by
    rw [lab_eq (rb _ (Rmem j)).2.2.1]
    exact hσlow _ (endsOut j _ (.inl rfl))
  have labB (j : Fin k) : lab (R j).2.2.2 < m := by
    rw [lab_eq (rb _ (Rmem j)).2.2.2]
    exact hσlow _ (endsOut j _ (.inr rfl))
  let es : Pairs := P.map fun r => (lab r.2.2.1, lab r.2.2.2)
  have hes_len : es.length = k := by simp [es, k]
  have hes_get (j : ℕ) (hj : j < es.length) :
      es[j] = (lab (R ⟨j, by simpa [hes_len] using hj⟩).2.2.1,
        lab (R ⟨j, by simpa [hes_len] using hj⟩).2.2.2) := by
    simp [es, R]
  have hPnd : P.Nodup := List.Nodup.of_map _ hnd
  have hsimple : es.Nodup ∧ ∀ e ∈ es, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es := by
    refine ⟨hPnd.map_on fun r hr s hs h => ?_, fun e he => ?_⟩
    · simp only [Prod.mk.injEq] at h
      exact (ap r hr s hs).2.2.2.2.2.2.1 (lab_inj (rb r hr).2.2.1 (rb s hs).2.2.1 h.1)
        (lab_inj (rb r hr).2.2.2 (rb s hs).2.2.2 h.2)
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
      obtain ⟨j, rfl⟩ := mem_R hr
      refine ⟨labA j, labB j, fun h => ?_, fun h => ?_⟩
      · have := lab_inj (rb _ hr).2.2.1 (rb _ hr).2.2.2 h
        exact (ap _ hr _ hr).2.2.2.2.2.2.2 ⟨this, this.symm⟩
      · obtain ⟨s, hs, hseq⟩ := List.mem_map.mp h
        simp only [Prod.mk.injEq] at hseq
        exact (ap _ hr _ hs).2.2.2.2.2.2.2
          ⟨(lab_inj (rb _ hs).2.2.2 (rb _ hr).2.2.1 hseq.2).symm,
            (lab_inj (rb _ hs).2.2.1 (rb _ hr).2.2.2 hseq.1).symm⟩
  -- The edges of the 2-subdivision are the images of the paths' edges.
  have key (u v : Fin n) : ((σ u).val, (σ v).val) ∈ twoSubdivisionEdges m es ↔
      ∃ j, PP (R j) u.val v.val := by
    rw [mem_twoSubdivisionEdges]
    have hA (j : Fin k) (u : Fin n) :
        (σ u).val = lab (R j).2.2.1 ↔ u.val = (R j).2.2.1 := by
      rw [lab_eq (rb _ (Rmem j)).2.2.1]
      exact ⟨fun h => congrArg Fin.val (σ.injective (Fin.ext h)), fun h => by
        rw [show u = ⟨(R j).2.2.1, (rb _ (Rmem j)).2.2.1⟩ from Fin.ext h]⟩
    have hB (j : Fin k) (u : Fin n) :
        (σ u).val = lab (R j).2.2.2 ↔ u.val = (R j).2.2.2 := by
      rw [lab_eq (rb _ (Rmem j)).2.2.2]
      exact ⟨fun h => congrArg Fin.val (σ.injective (Fin.ext h)), fun h => by
        rw [show u = ⟨(R j).2.2.2, (rb _ (Rmem j)).2.2.2⟩ from Fin.ext h]⟩
    have hX (j : Fin k) (u : Fin n) : (σ u).val = m + 2 * j.val ↔ u.val = (R j).1 := by
      rw [← hσx j]
      exact ⟨fun h => congrArg Fin.val (σ.injective (Fin.ext h)), fun h => by
        rw [show u = ⟨(R j).1, (rb _ (Rmem j)).1⟩ from Fin.ext h]⟩
    have hY (j : Fin k) (u : Fin n) : (σ u).val = m + 2 * j.val + 1 ↔ u.val = (R j).2.1 := by
      rw [← hσy j]
      exact ⟨fun h => congrArg Fin.val (σ.injective (Fin.ext h)), fun h => by
        rw [show u = ⟨(R j).2.1, (rb _ (Rmem j)).2.1⟩ from Fin.ext h]⟩
    constructor
    · rintro ⟨j, hj, h⟩
      let J : Fin k := ⟨j, by simpa [hes_len] using hj⟩
      rw [hes_get j hj] at h
      simp only [Prod.mk.injEq] at h
      refine ⟨J, ?_⟩
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact .inl ⟨(hA J u).mp h₁, (hX J v).mp h₂⟩
      · exact .inr (.inl ⟨(hX J u).mp h₁, (hY J v).mp h₂⟩)
      · exact .inr (.inr ⟨(hY J u).mp h₁, (hB J v).mp h₂⟩)
    · rintro ⟨J, h⟩
      have hj : J.val < es.length := by rw [hes_len]; exact J.isLt
      refine ⟨J.val, hj, ?_⟩
      rw [hes_get J.val hj]
      simp only [Prod.mk.injEq, Fin.eta]
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact .inl ⟨(hA J u).mpr h₁, (hX J v).mpr h₂⟩
      · exact .inr (.inl ⟨(hX J u).mpr h₁, (hY J v).mpr h₂⟩)
      · exact .inr (.inr ⟨(hY J u).mpr h₁, (hB J v).mpr h₂⟩)
  have hn : n = m + 2 * es.length := by rw [hes_len]; omega
  refine ⟨m, es, hsimple, ⟨{
    toEquiv := σ.trans (finCongr hn)
    map_rel_iff' := ?_ }⟩⟩
  intro u v
  simp only [Equiv.trans_apply, finCongr_apply, adj_iff, Fin.val_cast, ne_eq,
    Fin.cast_inj, EmbeddingLike.apply_eq_iff_eq]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h | h
    · obtain ⟨j, hj⟩ := (key u v).mp h
      exact pin _ (Rmem j) _ _ hj
    · obtain ⟨j, hj⟩ := (key v u).mp h
      exact (pin _ (Rmem j) _ _ hj).symm
  · have edge : ∀ a b : Fin n, (a.val, b.val) ∈ E →
        ((σ a).val, (σ b).val) ∈ twoSubdivisionEdges m es ∨
          ((σ b).val, (σ a).val) ∈ twoSubdivisionEdges m es := by
      intro a b hab
      obtain ⟨r, hr, hon⟩ := hcov _ hab
      obtain ⟨j, rfl⟩ := mem_R hr
      rcases onPath_iff.mp hon with h | h
      · exact .inl ((key a b).mpr ⟨j, h⟩)
      · exact .inr ((key b a).mpr ⟨j, h⟩)
    rcases h with h | h
    · exact edge u v h
    · exact (edge v u h).symm

/-! ### The 2-subdivision: completeness -/

private theorem subdivision_complete {n : ℕ} {E : Pairs}
    (hwf : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E)
    (h : IsTwoSubdivision (edgeGraph n E)) :
    ∃ P : List Row, (P.isEmpty || ascending (·.1) P (n, 0, 0, 0)) = true ∧
      (∀ r ∈ P, pathIn E r = true) ∧ (∀ e ∈ E, ∃ r ∈ P, onPath e r = true) ∧
      (∀ r ∈ P, ∀ s ∈ P, apart r s = true) ∧ P.length ≤ E.length ∧
      ∀ r ∈ P, r.1 < n ∧ r.2.1 < n ∧ r.2.2.1 < n ∧ r.2.2.2 < n := by
  classical
  obtain ⟨m, es, ⟨hnd, hes⟩, ⟨φ⟩⟩ := h
  set k := es.length with hk
  let ψ := φ.symm
  have hget (j : Fin k) : es[j.val] ∈ es := List.getElem_mem _
  have ha (j : Fin k) : es[j.val].1 < m + 2 * k := by have := (hes _ (hget j)).1; omega
  have hb (j : Fin k) : es[j.val].2 < m + 2 * k := by have := (hes _ (hget j)).2.1; omega
  let A (j : Fin k) : Fin n := ψ ⟨es[j.val].1, ha j⟩
  let B (j : Fin k) : Fin n := ψ ⟨es[j.val].2, hb j⟩
  let X (j : Fin k) : Fin n := ψ ⟨m + 2 * j.val, by omega⟩
  let Y (j : Fin k) : Fin n := ψ ⟨m + 2 * j.val + 1, by omega⟩
  let row (j : Fin k) : Row := ((X j).val, (Y j).val, (A j).val, (B j).val)
  have hv (p q : Fin (m + 2 * k)) : (ψ p).val = (ψ q).val ↔ p.val = q.val :=
    ⟨fun h => congrArg Fin.val (ψ.injective (Fin.ext h)), fun h => by rw [Fin.ext h]⟩
  have back (w : Fin n) (p : Fin (m + 2 * k)) (h : (φ w).val = p.val) : w.val = (ψ p).val := by
    rw [← Fin.ext h]
    simp [ψ]
  -- The three edges of the `j`-th path are edges of the graph.
  have hadj (j : Fin k) (p q : Fin (m + 2 * k)) (hpq : p.val ≠ q.val)
      (hmem : (p.val, q.val) ∈ twoSubdivisionEdges m es) :
      ((ψ p).val, (ψ q).val) ∈ E ∨ ((ψ q).val, (ψ p).val) ∈ E := by
    have hH : (edgeGraph (m + 2 * k) (twoSubdivisionEdges m es)).Adj p q :=
      adj_iff.mpr ⟨fun h => hpq (congrArg Fin.val h), .inl hmem⟩
    exact (adj_iff.mp (ψ.map_adj_iff.mpr hH)).2
  have hpath (j : Fin k) : pathIn E (row j) = true := by
    have hm := (hes _ (hget j)).1
    have hm' := (hes _ (hget j)).2.1
    refine pathIn_iff.mpr fun u v huv => ?_
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj j _ _ (by simp; omega)
        (mem_twoSubdivisionEdges.mpr ⟨j.val, j.isLt, .inl rfl⟩)
    · exact hadj j _ _ (by simp)
        (mem_twoSubdivisionEdges.mpr ⟨j.val, j.isLt, .inr (.inl rfl)⟩)
    · exact hadj j _ _ (by simp; omega)
        (mem_twoSubdivisionEdges.mpr ⟨j.val, j.isLt, .inr (.inr rfl)⟩)
  have hapart (i j : Fin k) : apart (row i) (row j) = true := by
    have hi := hes _ (hget i)
    have hj := hes _ (hget j)
    refine apart_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, fun h => ?_, fun h h' => ?_, fun ⟨h, h'⟩ => ?_⟩
    · intro h; have := (hv _ _).mp h; simp at this; omega
    · intro h; have := (hv _ _).mp h; simp at this; omega
    · intro h; have := (hv _ _).mp h; simp at this; omega
    · intro h; have := (hv _ _).mp h; simp at this; omega
    · intro h; have := (hv _ _).mp h; simp at this; omega
    · have := (hv _ _).mp h
      simp only at this
      rw [show i = j from Fin.ext (by omega)]
    · have e₁ := (hv _ _).mp h
      have e₂ := (hv _ _).mp h'
      have heq : es[i.val] = es[j.val] := Prod.ext e₁ e₂
      rw [show i = j from Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)]
    · have e₁ := (hv _ _).mp h
      have e₂ := (hv _ _).mp h'
      have heq : es[i.val] = (es[j.val].2, es[j.val].1) := Prod.ext e₁ e₂
      exact hj.2.2.2 (heq ▸ hget i)
  -- Order the rows by their first middle vertex.
  let J := (List.finRange k).mergeSort fun i j => decide ((X i).val ≤ (X j).val)
  let P := J.map row
  have hJnd : J.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_finRange k)
  have hJs : J.Pairwise fun i j => decide ((X i).val ≤ (X j).val) = true :=
    List.pairwise_mergeSort (fun a b c h₁ h₂ => by simp at *; omega)
      (fun a b => by simp; omega) _
  have hmemP {r : Row} : r ∈ P ↔ ∃ j, row j = r := by
    simp [P, J]
  have hlen : P.length = k := by simp [P, J]
  have hX (i j : Fin k) (h : (X i).val = (X j).val) : i = j := by
    have := (hv _ _).mp h
    simp only at this
    exact Fin.ext (by omega)
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hP : P = []
    · simp [hP]
    · refine Bool.or_eq_true_iff.mpr (.inr (ascending_iff.mpr ⟨hP, ?_, ?_⟩))
      · simp only [P, List.map_map]
        rw [List.pairwise_map]
        refine (hJs.and hJnd).imp fun {i j} ⟨hle, hne⟩ => ?_
        simp only [decide_eq_true_eq] at hle
        exact lt_of_le_of_ne hle fun h => hne (hX i j h)
      · intro r hr
        obtain ⟨j, rfl⟩ := hmemP.mp hr
        exact (X j).isLt
  · intro r hr
    obtain ⟨j, rfl⟩ := hmemP.mp hr
    exact hpath j
  · intro e he
    obtain ⟨h₁, h₂, hne, -⟩ := hwf e he
    let u : Fin n := ⟨e.1, h₁⟩
    let v : Fin n := ⟨e.2, h₂⟩
    have hG : (edgeGraph n E).Adj u v := adj_iff.mpr ⟨fun h => hne (congrArg Fin.val h), .inl he⟩
    have hH := adj_iff.mp (φ.map_adj_iff.mpr hG)
    -- Both orientations give a path edge of some row.
    have found (a b : Fin n) (hab : ((φ a).val, (φ b).val) ∈ twoSubdivisionEdges m es) :
        ∃ j, PP (row j) a.val b.val := by
      obtain ⟨j, hj, hp⟩ := mem_twoSubdivisionEdges.mp hab
      refine ⟨⟨j, hj⟩, ?_⟩
      simp only [Prod.mk.injEq] at hp
      rcases hp with ⟨p₁, p₂⟩ | ⟨p₁, p₂⟩ | ⟨p₁, p₂⟩
      · exact .inl ⟨back a _ p₁, back b ⟨m + 2 * j, by omega⟩ p₂⟩
      · exact .inr (.inl ⟨back a ⟨m + 2 * j, by omega⟩ p₁, back b ⟨m + 2 * j + 1, by omega⟩ p₂⟩)
      · exact .inr (.inr ⟨back a ⟨m + 2 * j + 1, by omega⟩ p₁, back b _ p₂⟩)
    rcases hH.2 with h | h
    · obtain ⟨j, hj⟩ := found u v h
      exact ⟨row j, hmemP.mpr ⟨j, rfl⟩, onPath_iff.mpr (.inl hj)⟩
    · obtain ⟨j, hj⟩ := found v u h
      exact ⟨row j, hmemP.mpr ⟨j, rfl⟩, onPath_iff.mpr (.inr hj)⟩
  · intro r hr s hs
    obtain ⟨i, rfl⟩ := hmemP.mp hr
    obtain ⟨j, rfl⟩ := hmemP.mp hs
    exact hapart i j
  · -- One edge of the graph per row: the edge between its first end and first middle vertex.
    rw [hlen]
    let f (j : Fin k) : ℕ × ℕ :=
      if ((A j).val, (X j).val) ∈ E then ((A j).val, (X j).val) else ((X j).val, (A j).val)
    have hf (j : Fin k) : f j ∈ E := by
      have := pathIn_iff.mp (hpath j) _ _ (.inl ⟨rfl, rfl⟩)
      simp only [f]
      split_ifs with h
      · exact h
      · exact this.resolve_left h
    have hfi : Set.InjOn f (Finset.univ : Finset (Fin k)) := by
      intro i _ j _ hij
      have aij := apart_iff.mp (hapart i j)
      simp only [f] at hij
      split_ifs at hij <;> simp only [Prod.mk.injEq] at hij
      · exact hX i j hij.2
      · exact absurd hij.2 aij.2.1
      · exact absurd hij.1 aij.2.1
      · exact hX i j hij.1
    calc k = (Finset.univ : Finset (Fin k)).card := by simp
      _ ≤ E.toFinset.card := Finset.card_le_card_of_injOn f
          (fun j _ => List.mem_toFinset.mpr (hf j)) hfi
      _ ≤ E.length := List.toFinset_card_le _
  · intro r hr
    obtain ⟨j, rfl⟩ := hmemP.mp hr
    exact ⟨(X j).isLt, (Y j).isLt, (A j).isLt, (B j).isLt⟩

/-! ### Soundness and completeness of the check -/

private theorem sound {i : MaxCutInstance} {c : Cert} (h : check i c = true) :
    WellFormed i ∧ MaxCutFeasible i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨C, T, W, P⟩ := c
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hC, hK⟩, hT⟩, hlen⟩, hsub⟩, hasc⟩, hpath⟩, hcov⟩, hap⟩ := h
  have hE := (GraphColoring.Verification.sound hC).1
  have hkeys : (P.map (·.1)).Pairwise (· < ·) := by
    rcases Bool.or_eq_true_iff.mp hasc with h0 | ha
    · rw [List.isEmpty_iff] at h0
      simp [h0]
    · exact (ascending_iff.mp ha).2.1
  refine ⟨⟨⟨hE.1, hE.2⟩, subdivision_sound
    (fun e he => ⟨(hE.2 e he).1, (hE.2 e he).2.1⟩) hkeys hpath hcov hap, hK⟩,
    cut_sound hE.1 hT hsub hlen⟩

private theorem complete {i : MaxCutInstance} (hw : WellFormed i) (hf : MaxCutFeasible i) :
    ∃ c : Cert, check i c = true ∧
      c.1.length = i.2.1.length ∧ (∀ y ∈ c.1, y.1 < 2 * i.2.1.length ∧ y.2 < 2 * i.2.1.length) ∧
      c.2.1.length ≤ i.2.1.length ∧ (∀ e ∈ c.2.1, e.1 < i.1 ∧ e.2 < i.1) ∧
      c.2.2.1.length = c.2.1.length ∧
      (∀ y ∈ c.2.2.1, y.1 < 2 * c.2.1.length ∧ y.2 < 2 * c.2.1.length) ∧
      c.2.2.2.length ≤ i.2.1.length ∧
      ∀ r ∈ c.2.2.2, r.1 < i.1 ∧ r.2.1 < i.1 ∧ r.2.2.1 < i.1 ∧ r.2.2.2 < i.1 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hmw, hsub, hK⟩ := hw
  have hE : GraphColoring.WellFormed (n, E, n) := ⟨hmw.1, hmw.2⟩
  have hgc : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible] using
      (GraphColoring.Graph (n, E, n)).colorable_of_fintype
  obtain ⟨C, hC, hCl, hCb⟩ := GraphColoring.Verification.complete hE hgc
  obtain ⟨T, W, hT, hTl, hTE, hWl, hWb⟩ := cut_complete hmw hf
  obtain ⟨P, hasc, hpath, hcov, hap, hPl, hPb⟩ := subdivision_complete hmw.2 hsub
  refine ⟨(C, T, W, P), ?_, hCl, hCb, hTE.length_le, fun e he =>
    ⟨(hmw.2 e (hTE.subset he)).1, (hmw.2 e (hTE.subset he)).2.1⟩, hWl, hWb, hPl, hPb⟩
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hC, hK⟩, hT⟩, hTl⟩, fun e he => hTE.subset he⟩, hasc⟩, hpath⟩, hcov⟩, hap⟩

/-! ### The check on raw bit strings -/

private abbrev Bits := List Bool

-- The four vertices `x`, `y`, `a`, `b` of a raw row.
private def rx (r : Bits) : Bits := firstFrame r
private def ry (r : Bits) : Bits := firstFrame (afterFrame r)
private def ra (r : Bits) : Bits := firstFrame (afterFrame (afterFrame r))
private def rb (r : Bits) : Bits := afterFrame (afterFrame (afterFrame r))

private def eqR (u v : Bits) : Bool := decide (decodeNat u = decodeNat v)

-- The raw edge `e` is `(u, v)`, read on the context `delimit u ++ v`.
private def hitR (c e : Bits) : Bool :=
  eqR (firstFrame e) (firstFrame c) && eqR (afterFrame e) (afterFrame c)

private def joinedR (E u v : Bits) : Bool :=
  anyF hitR (delimit u ++ v) E || anyF hitR (delimit v ++ u) E

private def pathInR (E r : Bits) : Bool :=
  joinedR E (ra r) (rx r) && joinedR E (rx r) (ry r) && joinedR E (ry r) (rb r)

private def sameR (e u v : Bits) : Bool :=
  eqR (firstFrame e) u && eqR (afterFrame e) v || eqR (firstFrame e) v && eqR (afterFrame e) u

private def onPathR (e r : Bits) : Bool :=
  sameR e (ra r) (rx r) || sameR e (rx r) (ry r) || sameR e (ry r) (rb r)

private def rowEqR (r s : Bits) : Bool :=
  eqR (rx r) (rx s) && eqR (ry r) (ry s) && eqR (ra r) (ra s) && eqR (rb r) (rb s)

private def apartR (r s : Bits) : Bool :=
  !eqR (rx r) (ry s) && !eqR (rx r) (ra s) && !eqR (rx r) (rb s) &&
    !eqR (ry r) (ra s) && !eqR (ry r) (rb s) &&
    (!eqR (ry r) (ry s) || rowEqR r s) &&
    (!(eqR (ra r) (ra s) && eqR (rb r) (rb s)) || rowEqR r s) &&
    !(eqR (ra r) (rb s) && eqR (rb r) (ra s))

private def covR (P e : Bits) : Bool := anyF onPathR e P

private def allApartR (P r : Bits) : Bool := allF apartR r P

private def memR (E t : Bits) : Bool := anyF MaximumLeafSpanningTree.pairEqRaw t E

-- The raw row `(n, 0, 0, 0)` placed after the last row.
private def sentinelRow (N : Bits) : Bits := delimit N ++ (delimit [] ++ (delimit [] ++ []))

private def gcInst2 (N T : Bits) : Bits := delimit N ++ (delimit T ++ bitEncode (2 : ℕ))

private def checkFields (N E K C T W P : Bits) : Bool :=
  GraphColoring.Verification.gcCheck (MaximumLeafSpanningTree.gcInst N E) C &&
    decide (0 < decodeNat K) && GraphColoring.Verification.gcCheck (gcInst2 N T) W &&
    frameCountEq K T && allF memR E T &&
    (P.isEmpty || all2 MaximumLeafSpanningTree.keyLtRaw [] P
      (afterFrame P ++ delimit (sentinelRow N))) &&
    allF pathInR E P && allF covR P E && allF allApartR P P

private def checkRaw (x w : Bits) : Bool :=
  checkFields (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
    (firstFrame w) (firstFrame (afterFrame w)) (firstFrame (afterFrame (afterFrame w)))
    (afterFrame (afterFrame (afterFrame w)))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := MaxCutInstance) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
    checkRaw q.1 q.2

/-! ### The raw check reads the decoded check -/

private theorem nat_of {p : Bits} {a : ℕ} (h : bitDecode (α := ℕ) p = some a) :
    decodeNat p = a := Option.some.inj h

private theorem isEmpty_eq {α : Type} [BitstringEncoding α] {x : Bits} {as : List α}
    (h : bitDecode x = some as) : x.isEmpty = as.isEmpty := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hl := length_eq_of_mapM_eq_some _ hm
  have hxe := blocks_decode_sound hb
  rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff, hxe, ← List.length_eq_zero_iff,
    ← List.length_eq_zero_iff (l := as), hl]
  cases bs with
  | nil => simp
  | cons b bs => simp

private theorem row_fields {w : Bits} {r : Row} (h : bitDecode w = some r) :
    decodeNat (rx w) = r.1 ∧ decodeNat (ry w) = r.2.1 ∧ decodeNat (ra w) = r.2.2.1 ∧
      decodeNat (rb w) = r.2.2.2 := by
  obtain ⟨h₁, h⟩ := decode_pair_fields h
  obtain ⟨h₂, h⟩ := decode_pair_fields h
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h
  exact ⟨nat_of h₁, nat_of h₂, nat_of h₃, nat_of h₄⟩

private theorem pair_fields {w : Bits} {p : ℕ × ℕ} (h : bitDecode w = some p) :
    decodeNat (firstFrame w) = p.1 ∧ decodeNat (afterFrame w) = p.2 := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact ⟨nat_of h₁, nat_of h₂⟩

private theorem joinedR_eq {Ew u v : Bits} {E : Pairs} (hE : bitDecode Ew = some E) :
    joinedR Ew u v = joined E (decodeNat u) (decodeNat v) := by
  unfold joinedR joined
  rw [anyF_decode (Q := fun e => decide (e = (decodeNat u, decodeNat v))) hE fun ew e he => by
      simp only [hitR, eqR, firstFrame_delimit, afterFrame_delimit, (pair_fields he).1,
        (pair_fields he).2, Prod.ext_iff, Bool.decide_and],
    anyF_decode (Q := fun e => decide (e = (decodeNat v, decodeNat u))) hE fun ew e he => by
      simp only [hitR, eqR, firstFrame_delimit, afterFrame_delimit, (pair_fields he).1,
        (pair_fields he).2, Prod.ext_iff, Bool.decide_and]]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
  exact or_congr ⟨fun ⟨e, he, h⟩ => h ▸ he, fun h => ⟨_, h, rfl⟩⟩
    ⟨fun ⟨e, he, h⟩ => h ▸ he, fun h => ⟨_, h, rfl⟩⟩

private theorem apartR_eq {rw sw : Bits} {r s : Row} (hr : bitDecode rw = some r)
    (hs : bitDecode sw = some s) : apartR rw sw = apart r s := by
  obtain ⟨r₁, r₂, r₃, r₄⟩ := row_fields hr
  obtain ⟨s₁, s₂, s₃, s₄⟩ := row_fields hs
  have he : rowEqR rw sw = decide (r = s) := by
    simp only [rowEqR, eqR, r₁, r₂, r₃, r₄, s₁, s₂, s₃, s₄, Prod.ext_iff, Bool.decide_and,
      Bool.and_assoc]
  simp only [apartR, apart, he, eqR, r₁, r₂, r₃, r₄, s₂, s₃, s₄]

private theorem decode_sentinelRow (N : Bits) :
    bitDecode (α := Row) (sentinelRow N) = some (decodeNat N, 0, 0, 0) := by
  simp only [sentinelRow, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, Option.bind_some]
  rfl

private theorem checkFields_eq {N Ew Kw Cw Tw Ww Pw : Bits} {n K : ℕ} {E C T W : Pairs}
    {P : List Row} (hN : bitDecode (α := ℕ) N = some n) (hE : bitDecode Ew = some E)
    (hK : bitDecode (α := ℕ) Kw = some K) (hC : bitDecode Cw = some C)
    (hT : bitDecode Tw = some T) (hW : bitDecode Ww = some W) (hP : bitDecode Pw = some P) :
    checkFields N Ew Kw Cw Tw Ww Pw = check (n, E, K) (C, T, W, P) := by
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance) (gcInst2 N Tw) =
      some (n, T, 2) := by
    simp only [gcInst2, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hN, hT, bitDecode_bitEncode, Option.map_some]
  have h1 : allF memR Ew Tw = T.all fun e => decide (e ∈ E) := by
    refine allF_decode hT fun tw t ht => ?_
    unfold memR
    rw [anyF_decode (Q := fun e => decide (t = e)) hE fun ew e he =>
      MaximumLeafSpanningTree.pairEqRaw_eq ht he]
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨e, he, h⟩ => h ▸ he, fun h => ⟨_, h, rfl⟩⟩
  have h2 : all2 MaximumLeafSpanningTree.keyLtRaw [] Pw (afterFrame Pw ++ delimit (sentinelRow N)) =
      ascending (·.1) P (n, 0, 0, 0) := by
    rw [all2_decode (Q := fun a b : Row => decide (a.1 < b.1)) hP
      (MaximumLeafSpanningTree.decode_shift hP (decode_sentinelRow N))
      fun ρw σw a b ha hb => by
        simp only [MaximumLeafSpanningTree.keyLtRaw]
        rw [show decodeNat (firstFrame ρw) = a.1 from (row_fields ha).1,
          show decodeNat (firstFrame σw) = b.1 from (row_fields hb).1], nat_of hN]
    rfl
  have h3 : allF pathInR Ew Pw = P.all (pathIn E) := by
    refine allF_decode hP fun rw r hr => ?_
    obtain ⟨r₁, r₂, r₃, r₄⟩ := row_fields hr
    simp only [pathInR, pathIn, joinedR_eq hE, r₁, r₂, r₃, r₄]
  have h4 : allF covR Pw Ew = E.all fun e => P.any (onPath e) := by
    refine allF_decode hE fun ew e he => ?_
    obtain ⟨e₁, e₂⟩ := pair_fields he
    unfold covR
    refine anyF_decode hP fun rw r hr => ?_
    obtain ⟨r₁, r₂, r₃, r₄⟩ := row_fields hr
    obtain ⟨u, v⟩ := e
    simp only [onPathR, onPath, sameR, same, eqR, e₁, e₂, r₁, r₂, r₃, r₄, Prod.ext_iff,
      Bool.decide_and]
  have h5 : allF allApartR Pw Pw = P.all fun r => P.all (apart r) := by
    refine allF_decode hP fun rw r hr => ?_
    unfold allApartR
    exact allF_decode hP fun sw s hs => apartR_eq hr hs
  rw [checkFields, check, MaximumLeafSpanningTree.gcCheck_eq hN hE hC]
  simp only [GraphColoring.Verification.gcCheck, hg, hW, nat_of hK, frameCountEq_decode hT,
    isEmpty_eq hP, h1, h2, h3, h4, h5]

private theorem checkRaw_eq {x w : Bits} {i : MaxCutInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨C, T, W, P⟩ := c
  obtain ⟨hN, hx'⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx'
  obtain ⟨hC, hw'⟩ := decode_pair_fields hw
  obtain ⟨hT, hw''⟩ := decode_pair_fields hw'
  obtain ⟨hW, hP⟩ := decode_pair_fields hw''
  exact checkFields_eq hN hE hK hC hT hW hP

/-! ### The verifier is polynomial-time -/

private theorem polyEqR {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => eqR (u s) (v s) :=
  polyNatEq hu hv

private theorem polyJoined {E u v : Bits → Bits} (hE : IsPolyTime E) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun s => joinedR (E s) (u s) (v s) := by
  have ff := polyFirstFrame
  have af := polyAfterFrame
  have hit : IsPolyTime fun s => hitR (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyEqR (af.comp ff) (ff.comp ff)) (polyEqR (af.comp af) (ff.comp af))
  exact combine Bool.or (polyAnyF hit (polyPack hu hv) hE) (polyAnyF hit (polyPack hv hu) hE)

private theorem polySame {e u v : Bits → Bits} (he : IsPolyTime e) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun s => sameR (e s) (u s) (v s) := by
  have ff := polyFirstFrame
  have af := polyAfterFrame
  exact combine Bool.or
    (combine Bool.and (polyEqR (he.comp ff) hu) (polyEqR (he.comp af) hv))
    (combine Bool.and (polyEqR (he.comp ff) hv) (polyEqR (he.comp af) hu))

private theorem polyCheckFields {N E K C T W P : Bits → Bits} (hN : IsPolyTime N)
    (hE : IsPolyTime E) (hK : IsPolyTime K) (hC : IsPolyTime C) (hT : IsPolyTime T)
    (hW : IsPolyTime W) (hP : IsPolyTime P) :
    IsPolyTime fun s => checkFields (N s) (E s) (K s) (C s) (T s) (W s) (P s) := by
  have ff := polyFirstFrame
  have af := polyAfterFrame
  have dl := Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit
  have app := @Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
  have cst := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  -- The fields of a row read from `g`.
  have rx' {g : Bits → Bits} (hg : IsPolyTime g) : IsPolyTime fun s => rx (g s) := hg.comp ff
  have ry' {g : Bits → Bits} (hg : IsPolyTime g) : IsPolyTime fun s => ry (g s) :=
    (hg.comp af).comp ff
  have ra' {g : Bits → Bits} (hg : IsPolyTime g) : IsPolyTime fun s => ra (g s) :=
    ((hg.comp af).comp af).comp ff
  have rb' {g : Bits → Bits} (hg : IsPolyTime g) : IsPolyTime fun s => rb (g s) :=
    ((hg.comp af).comp af).comp af
  have hpath : IsPolyTime fun s => pathInR (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyJoined ff (ra' af) (rx' af))
      (polyJoined ff (rx' af) (ry' af))) (polyJoined ff (ry' af) (rb' af))
  have hon : IsPolyTime fun s => onPathR (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (polySame ff (ra' af) (rx' af))
      (polySame ff (rx' af) (ry' af))) (polySame ff (ry' af) (rb' af))
  have hcov : IsPolyTime fun s => covR (firstFrame s) (afterFrame s) := polyAnyF hon af ff
  have hrowEq : IsPolyTime fun s => rowEqR (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyEqR (rx' ff) (rx' af))
      (polyEqR (ry' ff) (ry' af))) (polyEqR (ra' ff) (ra' af))) (polyEqR (rb' ff) (rb' af))
  have hapart : IsPolyTime fun s => apartR (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (combine Bool.and (polyNotB (polyEqR (rx' ff) (ry' af)))
        (polyNotB (polyEqR (rx' ff) (ra' af)))) (polyNotB (polyEqR (rx' ff) (rb' af))))
        (polyNotB (polyEqR (ry' ff) (ra' af)))) (polyNotB (polyEqR (ry' ff) (rb' af))))
      (combine Bool.or (polyNotB (polyEqR (ry' ff) (ry' af))) hrowEq))
      (combine Bool.or (polyNotB (combine Bool.and (polyEqR (ra' ff) (ra' af))
        (polyEqR (rb' ff) (rb' af)))) hrowEq))
      (polyNotB (combine Bool.and (polyEqR (ra' ff) (rb' af)) (polyEqR (rb' ff) (ra' af))))
  have hall : IsPolyTime fun s => allApartR (firstFrame s) (afterFrame s) :=
    polyAllF hapart af ff
  have hpe : IsPolyTime fun s => MaximumLeafSpanningTree.pairEqRaw (firstFrame s)
      (afterFrame s) :=
    combine Bool.and (polyNatEq (ff.comp ff) (af.comp ff)) (polyNatEq (ff.comp af) (af.comp af))
  have hmem : IsPolyTime fun s => memR (firstFrame s) (afterFrame s) := polyAnyF hpe af ff
  have hkey : IsPolyTime fun s => MaximumLeafSpanningTree.keyLtRaw (firstFrame s)
      (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatLt ((af.comp ff).comp ff) ((af.comp af).comp ff)
  have g₁ := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (app (app (hN.comp dl) (hE.comp dl)) hN) hC).comp
      GraphColoring.Verification.isPolyTime_gcCheck
  have g₂ := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (app (hN.comp dl) (app (hT.comp dl) (cst (bitEncode (2 : ℕ))))) hW).comp
      GraphColoring.Verification.isPolyTime_gcCheck
  have hpos : IsPolyTime fun s => decide (0 < decodeNat (K s)) := polyNatLt (cst []) hK
  have asc := combine Bool.or (hP.comp polyIsEmpty) (polyAll2 hkey (cst []) hP
    (app (hP.comp af) ((app (hN.comp dl) (cst (delimit [] ++ (delimit [] ++ [])))).comp dl)))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and g₁ hpos) g₂)
      (polyFrameCountEq hK hT)) (polyAllF hmem hE hT)) asc) (polyAllF hpath hE hP))
      (polyAllF hcov hP hE)) (polyAllF hall hP hP)

private theorem polyVerify : IsPolyTime verify := by
  have ff := polyFirstFrame
  have af := polyAfterFrame
  have unf : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have inX := ff.comp unf
  have inW := af.comp unf
  have dpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have dinst : PolyDecodable MaxCutInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list dpair)
      polyDecodable_nat)
  have drow : PolyDecodable Row := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat))
  have dcert : PolyDecodable Cert :=
    polyDecodable_prod (polyDecodable_list dpair) (polyDecodable_prod (polyDecodable_list dpair)
      (polyDecodable_prod (polyDecodable_list dpair) (polyDecodable_list drow)))
  have raw := polyCheckFields (inX.comp ff) ((inX.comp af).comp ff) ((inX.comp af).comp af)
    (inW.comp ff) ((inW.comp af).comp ff) (((inW.comp af).comp af).comp ff)
    (((inW.comp af).comp af).comp af)
  have h := combine Bool.and (combine Bool.and (dinst _ inX) (dcert _ inW)) raw
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  rcases q with ⟨x, w⟩
  have henc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [henc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify, checkRaw]

/-! ### Certificate length and the theorem -/

private theorem cert_short {x : Bits} {n K : ℕ} {E : Pairs} (hx : bitDecode x = some (n, E, K))
    {c : Cert} (hCl : c.1.length = E.length)
    (hCb : ∀ y ∈ c.1, y.1 < 2 * E.length ∧ y.2 < 2 * E.length)
    (hTl : c.2.1.length ≤ E.length) (hTb : ∀ e ∈ c.2.1, e.1 < n ∧ e.2 < n)
    (hWl : c.2.2.1.length = c.2.1.length)
    (hWb : ∀ y ∈ c.2.2.1, y.1 < 2 * c.2.1.length ∧ y.2 < 2 * c.2.1.length)
    (hPl : c.2.2.2.length ≤ E.length)
    (hPb : ∀ r ∈ c.2.2.2, r.1 < n ∧ r.2.1 < n ∧ r.2.2.1 < n ∧ r.2.2.2 < n) :
    (bitEncode c).length ≤ (Polynomial.C 200 * (Polynomial.X + 1) ^ 2).eval x.length := by
  obtain ⟨C, T, W, P⟩ := c
  simp only at hCl hCb hTl hTb hWl hWb hPl hPb
  have hE : E.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  obtain ⟨p, q, rfl, hp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have hn : n.size ≤ p.length + 1 := by
    rw [← nat_of hp]
    exact MaximumWeightConnectedSubgraph.size_decodeNat_le p
  set L := (delimit p ++ q).length
  have hpL : p.length + 1 ≤ L := by simp only [L, List.length_append, length_delimit]; omega
  have sz : ∀ a : ℕ, a < n → (bitEncode a).length ≤ L := fun a ha => by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size ha.le).trans (by omega)
  have h₁ := GraphColoring.Verification.witness_length_le C (2 * E.length) hCb
  have h₂ := GraphColoring.Verification.witness_length_le W (2 * T.length) hWb
  have h₃ := MaximumLeafSpanningTree.length_encode_list_le T (B := 3 * L + 1) fun e he => by
    change (delimit (bitEncode e.1) ++ bitEncode e.2).length ≤ _
    have := sz _ (hTb e he).1
    have := sz _ (hTb e he).2
    simp only [List.length_append, length_delimit]
    omega
  have h₄ := MaximumLeafSpanningTree.length_encode_list_le P (B := 7 * L + 3) fun r hr => by
    change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++
      (delimit (bitEncode r.2.2.1) ++ bitEncode r.2.2.2))).length ≤ _
    have := sz _ (hPb r hr).1
    have := sz _ (hPb r hr).2.1
    have := sz _ (hPb r hr).2.2.1
    have := sz _ (hPb r hr).2.2.2
    simp only [List.length_append, length_delimit]
    omega
  rw [hCl] at h₁
  rw [hWl] at h₂
  change (delimit (bitEncode C) ++ (delimit (bitEncode T) ++
    (delimit (bitEncode W) ++ bitEncode P))).length ≤ _
  simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have hEL : E.length ≤ L := hE
  have b₁ : E.length * (6 * (2 * E.length) + 3) ≤ L * (12 * L + 3) :=
    Nat.mul_le_mul hEL (by omega)
  have b₂ : T.length * (6 * (2 * T.length) + 3) ≤ L * (12 * L + 3) :=
    Nat.mul_le_mul (hTl.trans hEL) (by omega)
  have b₃ : T.length * (2 * (3 * L + 1) + 1) ≤ L * (6 * L + 3) :=
    Nat.mul_le_mul (hTl.trans hEL) (by omega)
  have b₄ : P.length * (2 * (7 * L + 3) + 1) ≤ L * (14 * L + 7) :=
    Nat.mul_le_mul (hPl.trans hEL) (by omega)
  nlinarith

/-- **SIMPLE MAX CUT on 2-subdivision graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
theorem simpleMaxCutTwoSubdivision_mem_NP :
    simpleMaxCutTwoSubdivisionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 200 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MaxCutInstance) x with
  | none => simp [simpleMaxCutTwoSubdivisionDec, hx, verify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [simpleMaxCutTwoSubdivisionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := complete hw hf
      refine ⟨bitEncode c, cert_short hx h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
        checkRaw_eq hx (bitDecode_bitEncode c), hc]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw_eq hx hw] at hv
        exact sound hv

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTwoSubdivision
