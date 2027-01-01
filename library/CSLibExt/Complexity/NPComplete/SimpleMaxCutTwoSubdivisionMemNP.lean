/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutTwoSubdivisionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith

/-!
# SIMPLE MAX CUT on 2-subdivision graphs belongs to NP

This module proves `simpleMaxCutTwoSubdivision_mem_NP`. The verifier and its proofs are derived
here.

We check a cut and a decomposition into paths on decoded values, then apply
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` to handle the bit strings.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTwoSubdivision

open MetaMathlibExt BitstringEncoding
open MaxCut (MaxCutInstance MaxCutFeasible)
open MinimumCutLinearArrangementTwoSubdivisionPlanar (IsTwoSubdivision twoSubdivisionEdges)
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_list_le)

/-! ### The check on decoded certificates -/

-- Certificate: `(S, P)`. `S` lists one side of the cut. Each row `(x, y, a, b)` of `P`
-- describes the path `a - x - y - b` replacing an edge `ab`. We check that the first middle
-- vertices `x` are distinct and the paths' edges are exactly the edges of `E`.
private abbrev Pairs := List (ℕ × ℕ)
private abbrev Row := ℕ × ℕ × ℕ × ℕ
private abbrev Cert := List ℕ × List Row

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

private def crosses (S : List ℕ) (e : ℕ × ℕ) : Bool :=
  decide ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))

private def check (i : MaxCutInstance) (c : Cert) : Bool :=
  decide (i.2.1.dedup = i.2.1) && i.2.1.all (fun e =>
    decide (e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1)) &&
    decide (0 < i.2.2) && c.1.all (fun v => decide (v < i.1)) &&
    decide (i.2.2 ≤ (i.2.1.filter (crosses c.1)).length) &&
    decide ((c.2.map Prod.fst).dedup = c.2.map Prod.fst) &&
    c.2.all (pathIn i.2.1) && i.2.1.all (fun e => c.2.any (onPath e)) &&
    c.2.all fun r => c.2.all (apart r)

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck : PolyRaw (fun z : MaxCutInstance × Cert => check z.1 z.2) := by
  unfold check crosses pathIn joined onPath same apart
  simp only [ne_eq, Bool.decide_or, Bool.decide_and, decide_not]
  fun_prop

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

-- Only the endpoints of crossing edges matter. In particular, the list we build need not
-- include any of the potentially exponentially many isolated vertices.
private theorem cut_complete {n K : ℕ} {E : Pairs} (hf : MaxCutFeasible (n, E, K)) :
    ∃ S : List ℕ, (∀ v ∈ S, v < n) ∧ K ≤ (E.filter (crosses S)).length ∧
      S.length ≤ 2 * E.length := by
  obtain ⟨A, hA, cut, hsub, hK, hcross⟩ := hf
  let ends := cut.map Prod.fst ++ cut.map Prod.snd
  let S := ends.filter fun v => decide (v ∈ A)
  have mem {v : ℕ} (hv : v ∈ ends) : v ∈ S ↔ v ∈ A := by simp [S, hv]
  refine ⟨S, fun v hv => hA v (of_decide_eq_true (List.mem_filter.mp hv).2), ?_, ?_⟩
  · have hall : cut.filter (crosses S) = cut := by
      refine List.filter_eq_self.mpr fun e he => ?_
      have h₁ : e.1 ∈ ends := List.mem_append_left _ (List.mem_map_of_mem he)
      have h₂ : e.2 ∈ ends := List.mem_append_right _ (List.mem_map_of_mem he)
      simpa only [crosses, decide_eq_true_eq, mem h₁, mem h₂] using hcross e he
    have h := (hsub.filter (crosses S)).length_le
    rw [hall] at h
    exact hK.trans h
  · apply (List.length_filter_le _ _).trans
    simp only [ends, List.length_append, List.length_map, two_mul]
    exact Nat.add_le_add hsub.length_le hsub.length_le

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
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (hnd : (P.map Prod.fst).Nodup)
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
    ∃ P : List Row, (P.map Prod.fst).Nodup ∧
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
  let P := (List.finRange k).map row
  have hmemP {r : Row} : r ∈ P ↔ ∃ j, row j = r := by simp [P]
  have hlen : P.length = k := by simp [P]
  have hX (i j : Fin k) (h : (X i).val = (X j).val) : i = j := by
    have := (hv _ _).mp h
    simp only at this
    exact Fin.ext (by omega)
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.map_map]
    exact (List.nodup_finRange k).map fun i j => hX i j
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
  obtain ⟨S, P⟩ := c
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, List.dedup_eq_self, and_assoc] at h
  obtain ⟨hnd, hE, hK, hS, hcut, hkeys, hpath, hcov, hap⟩ := h
  refine ⟨⟨⟨hnd, hE⟩, subdivision_sound (fun e he => ⟨(hE e he).1, (hE e he).2.1⟩)
    hkeys hpath hcov hap, hK⟩, S.toFinset, fun v hv => hS v (List.mem_toFinset.mp hv),
    E.filter (crosses S), List.filter_sublist, hcut, fun e he => ?_⟩
  simpa only [crosses, decide_eq_true_eq, List.mem_toFinset] using (List.mem_filter.mp he).2

private theorem complete (i : MaxCutInstance) (h : WellFormed i ∧ MaxCutFeasible i) :
    ∃ c : Cert, check i c = true ∧ (bitEncode c).length ≤
      (Polynomial.C 22 * (Polynomial.X + 1) ^ 2).eval (bitEncode i).length := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨⟨hw, hsub, hK⟩, hf⟩ := h
  obtain ⟨S, hS, hcut, hSl⟩ := cut_complete hf
  obtain ⟨P, hkeys, hpath, hcov, hap, hPl, hPb⟩ := subdivision_complete hw.2 hsub
  refine ⟨(S, P), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      decide_eq_true_eq, List.dedup_eq_self, and_assoc]
    exact ⟨hw.1, hw.2, hK, hS, hcut, hkeys, hpath, hcov, hap⟩
  -- The witness built above uses at most two cut-side entries and one path row per input edge.
  set L := (bitEncode (n, E, K)).length
  have hE : E.length ≤ L := by
    have := PolyRaw.length_le_encode_list E
    simp only [L, length_bitEncode_prod]
    omega
  have sz {v : ℕ} (hv : v < n) : (bitEncode v).length ≤ L := by
    simp only [L, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    have := Nat.size_le_size hv.le
    omega
  have bS : (bitEncode S).length ≤ 2 * L * (2 * L + 1) :=
    (length_bitEncode_list_le fun v hv => sz (hS v hv)).trans
      (Nat.mul_le_mul (hSl.trans (Nat.mul_le_mul_left 2 hE)) le_rfl)
  have bP : (bitEncode P).length ≤ L * (2 * (7 * L + 3) + 1) := by
    refine (length_bitEncode_list_le (m := 7 * L + 3) ?_).trans
      (Nat.mul_le_mul (hPl.trans hE) le_rfl)
    intro r hr
    obtain ⟨hx, hy, ha, hb⟩ := hPb r hr
    simp only [length_bitEncode_prod]
    have := sz hx
    have := sz hy
    have := sz ha
    have := sz hb
    omega
  rw [length_bitEncode_prod]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  nlinarith only [bS, bP]

/-- **SIMPLE MAX CUT on 2-subdivision graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
theorem simpleMaxCutTwoSubdivision_mem_NP :
    simpleMaxCutTwoSubdivisionDec ∈ Cslib.Complexity.NP := by
  have cp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have dp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have ci : PolyCanonical MaxCutInstance := polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod (polyCanonical_list cp) polyCanonical_nat)
  have di : PolyDecodable MaxCutInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list dp) polyDecodable_nat)
  have cr : PolyCanonical Row := polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod polyCanonical_nat cp)
  have dr : PolyDecodable Row := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat dp)
  have cc : PolyCanonical Cert := polyCanonical_prod (polyCanonical_list polyCanonical_nat)
    (polyCanonical_list cr)
  have dc : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list polyDecodable_nat)
    (polyDecodable_list dr)
  refine mem_NP_of_polyRaw ci di cc dc (P := fun i => WellFormed i ∧ MaxCutFeasible i)
    (fun x => ?_) polyCheck (fun _ _ => sound) (Polynomial.C 22 * (Polynomial.X + 1) ^ 2) complete
  cases hx : bitDecode (α := MaxCutInstance) x <;> simp [simpleMaxCutTwoSubdivisionDec, hx]

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTwoSubdivision
