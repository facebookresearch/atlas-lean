/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Basic.Real.Basic
public import CSLibExt.Computability.CookLevin

import CSLibExt.Computability.Complexity.Karp.BinaryCspEmit
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to TEMPORAL CONSTRAINT SATISFACTION

This module proves
`satDec_polyManyOneRed_temporalConstraintSatisfaction`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TemporalConstraintSatisfaction

/-- A rational endpoint `(p, m, d)`, standing for `(p - m) / d`. -/
abbrev Endpoint := ℕ × ℕ × ℕ

/-- The value `(p - m) / d` of an endpoint. -/
def Endpoint.val (e : Endpoint) : ℚ := ((e.1 : ℤ) - e.2.1 : ℚ) / e.2.2

/-- An instance: the number `n` of variables, unary constraints `(i, intervals)`, and binary
constraints `(i, j, intervals)`, each interval a pair of endpoints `(a, b)`. -/
abbrev TemporalConstraintSatisfactionInstance :=
  ℕ × List (ℕ × List (Endpoint × Endpoint)) × List (ℕ × ℕ × List (Endpoint × Endpoint))

/-- An interval `[a, b]` is well formed: positive denominators and `a ≤ b`. -/
def IntervalOK (I : Endpoint × Endpoint) : Prop :=
  0 < I.1.2.2 ∧ 0 < I.2.2.2 ∧ I.1.val ≤ I.2.val

/-- Well-formedness of an instance: every constraint is on variables `< n`, and every interval
is well formed. -/
def WellFormed (i : TemporalConstraintSatisfactionInstance) : Prop :=
  (∀ c ∈ i.2.1, c.1 < i.1 ∧ ∀ I ∈ c.2, IntervalOK I) ∧
    ∀ c ∈ i.2.2, c.1 < i.1 ∧ c.2.1 < i.1 ∧ ∀ I ∈ c.2.2, IntervalOK I

/-- A real value lies in one of the intervals of a constraint. -/
def InSome (x : ℝ) (Is : List (Endpoint × Endpoint)) : Prop :=
  ∃ I ∈ Is, (I.1.val : ℝ) ≤ x ∧ x ≤ (I.2.val : ℝ)

/-- The network is consistent: some real assignment `X` satisfies, for each listed unary entry
`(i, A)`, that `Xᵢ` lies in one of the intervals of `A`, and, for each listed binary entry
`(i, j, B)`, that `Xⱼ - Xᵢ` lies in one of the intervals of `B`. The conditions are quantified
over each listed entry: the intervals of separate entries on one variable or pair are not
pooled. One assignment `X` serves every entry, so an absent entry imposes no direct constraint;
other entries can still restrict the variable or difference. -/
def TemporalConstraintSatisfactionFeasible
    (i : TemporalConstraintSatisfactionInstance) : Prop :=
  ∃ X : ℕ → ℝ, (∀ c ∈ i.2.1, InSome (X c.1) c.2) ∧
    ∀ c ∈ i.2.2, InSome (X c.2.1 - X c.1) c.2.2

open Classical in
/-- TEMPORAL CONSTRAINT SATISFACTION as a decision problem over bitstrings. -/
noncomputable def temporalConstraintSatisfactionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TemporalConstraintSatisfactionInstance) x with
  | some i => decide (WellFormed i ∧ TemporalConstraintSatisfactionFeasible i)
  | none => false

section Helpers

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool

private def point (p m : ℕ) : Endpoint × Endpoint := ((p, m, 1), (p, m, 1))

private def palette : List (Endpoint × Endpoint) := [point 0 0, point 1 0, point 2 0]

private def differences (loop : Bool) : List (Endpoint × Endpoint) :=
  if loop then [point 0 0] else [point 0 2, point 0 1, point 1 0, point 2 0]

private def network (n : ℕ) (es : List (ℕ × ℕ)) : TemporalConstraintSatisfactionInstance :=
  (n, es.map (fun e => (e.1, palette)) ++ es.map (fun e => (e.2, palette)),
    es.map fun e => (e.1, e.2, differences (decide (e.1 = e.2))))

private theorem point_ok (p m : ℕ) : IntervalOK (point p m) := by
  simp [IntervalOK, point]

private theorem palette_ok : ∀ I ∈ palette, IntervalOK I := by
  simp [palette, point_ok]

private theorem differences_ok (b : Bool) : ∀ I ∈ differences b, IntervalOK I := by
  cases b <;> simp [differences, point_ok]

private theorem network_wellFormed (n : ℕ) (es : List (ℕ × ℕ)) :
    WellFormed (network n es) ↔ ∀ e ∈ es, e.1 < n ∧ e.2 < n := by
  simp only [WellFormed, network, List.forall_mem_append, List.forall_mem_map]
  constructor
  · intro h e he
    exact ⟨(h.2 e he).1, (h.2 e he).2.1⟩
  · intro h
    exact ⟨⟨fun e he => ⟨(h e he).1, palette_ok⟩,
      fun e he => ⟨(h e he).2, palette_ok⟩⟩,
      fun e he => ⟨(h e he).1, (h e he).2, differences_ok _⟩⟩

private theorem in_palette (x : ℝ) : InSome x palette ↔ x = 0 ∨ x = 1 ∨ x = 2 := by
  norm_num [InSome, palette, point, Endpoint.val]
  simp only [← le_antisymm_iff, eq_comm]

private theorem in_differences (x : ℝ) (b : Bool) :
    InSome x (differences b) ↔
      if b then x = 0 else x = -2 ∨ x = -1 ∨ x = 1 ∨ x = 2 := by
  cases b <;> norm_num [InSome, differences, point, Endpoint.val]
  all_goals simp only [← le_antisymm_iff, eq_comm]

private noncomputable def color (x : ℝ) : Fin 3 := if x = 0 then 0 else if x = 1 then 1 else 2

private theorem color_injective {x y : ℝ} (hx : InSome x palette) (hy : InSome y palette)
    (h : color x = color y) : x = y := by
  rcases (in_palette x).mp hx with rfl | rfl | rfl <;>
    rcases (in_palette y).mp hy with rfl | rfl | rfl <;> norm_num [color] at *

private theorem nat_in_palette (c : Fin 3) : InSome (c.val : ℝ) palette := by
  rw [in_palette]
  have h := c.isLt
  have : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
  rcases this with h | h | h <;> simp [h]

private theorem nat_in_differences (a b : Fin 3) (h : a ≠ b) :
    InSome ((b.val : ℝ) - a.val) (differences false) := by
  rw [in_differences]
  have ha := a.isLt
  have hb := b.isLt
  have hn : a.val ≠ b.val := fun he => h (Fin.ext he)
  have h₁ : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
  have h₂ : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
  rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂ <;>
    norm_num [h₁, h₂] at hn <;> norm_num [h₁, h₂]

private theorem network_feasible {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    TemporalConstraintSatisfactionFeasible (network n es) ↔ (edgeGraph n es).Colorable 3 := by
  constructor
  · rintro ⟨X, hu, he⟩
    have hp (e : ℕ × ℕ) (h : e ∈ es) : InSome (X e.1) palette ∧ InSome (X e.2) palette := by
      constructor
      · exact hu _ (List.mem_append_left _ (List.mem_map.mpr ⟨e, h, rfl⟩))
      · exact hu _ (List.mem_append_right _ (List.mem_map.mpr ⟨e, h, rfl⟩))
    have hd (e : ℕ × ℕ) (h : e ∈ es) (hne : e.1 ≠ e.2) : color (X e.1) ≠ color (X e.2) := by
      intro hc
      have hh := he _ (List.mem_map.mpr ⟨e, h, rfl⟩)
      have hv := color_injective (hp e h).1 (hp e h).2 hc
      simp only [in_differences, hne, decide_false, Bool.false_eq_true, ↓reduceIte] at hh
      rw [hv, sub_self] at hh
      norm_num at hh
    refine ⟨SimpleGraph.Coloring.mk (fun i : Fin n => color (X i)) ?_⟩
    intro u v huv
    simp only [edgeGraph, SimpleGraph.fromRel_adj] at huv
    obtain ⟨hne, hm | hm⟩ := huv
    · exact hd (u.val, v.val) hm (fun h => hne (Fin.ext h))
    · exact (hd (v.val, u.val) hm (fun h => hne (Fin.ext h.symm))).symm
  · rintro ⟨C⟩
    let X (i : ℕ) : ℝ := if h : i < n then (C ⟨i, h⟩).val else 0
    have hx (i : ℕ) (h : i < n) : X i = (C ⟨i, h⟩).val := by simp [X, h]
    refine ⟨X, ?_, ?_⟩
    · intro c hc
      simp only [network, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · rw [hx _ (hb e he).1]
        exact nat_in_palette _
      · rw [hx _ (hb e he).2]
        exact nat_in_palette _
    · intro c hc
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      by_cases hn : e.1 = e.2
      · simp [hn, in_differences]
      · simp only [hn, decide_false]
        rw [hx _ (hb e he).1, hx _ (hb e he).2]
        apply nat_in_differences
        apply C.valid
        simp only [edgeGraph, SimpleGraph.fromRel_adj]
        exact ⟨fun h => hn (congrArg Fin.val h), Or.inl he⟩

private theorem encode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

private theorem encode_list {α : Type} [BitstringEncoding α] (as : List α) :
    bitEncode as = (as.map fun a => delimit (bitEncode a)).flatten := by
  change ((as.map bitEncode).map delimit).flatten = _
  rw [List.map_map]
  rfl

private theorem polyFramedLength :
    IsPolyTime (fun x : Bits => delimit (Computability.encodeNat x.length)) := by
  open Turing Function MetaMathlibExt.TM2Program in
    let c := Cslib.Complexity.PolynomialEncoding.UnaryNat.component true
    apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
      (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
      _ (Polynomial.C 708 * Polynomial.X + Polynomial.C 304) rfl
    intro x
    let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
    obtain ⟨U, hr, ho, _⟩ := Cslib.Complexity.PolynomialEncoding.UnaryNat.run_framed
      x.length [] false S (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S])
    exact ⟨false, U,
      by simpa [c, S, Cslib.Complexity.PolynomialEncoding.UnaryNat.component] using hr,
      by change U .O = List.map id _; simpa using ho⟩

private def unaryStep (second : Bool) : Fin 3 × Bool → Bool → (Fin 3 × Bool) × Bits
  | (q, payload), b =>
    if q = 2 then ((2, false), [])
    else if payload then ((q, false), if decide (q = 1) = second then [b] else [])
    else if b then ((q, true), if decide (q = 1) = second then [true] else [])
    else ((if q = 0 then 1 else 2, false), if decide (q = 1) = second then [false] else [])

private def unaryFinish (_ : Fin 3 × Bool) : Bits := bitEncode palette

private def unaryMap (second : Bool) : Bits → Bits :=
  frameMap (unaryStep second) unaryFinish (0, false)

private theorem unary_scan_frame (second : Bool) (q : Fin 3) (hq : q ≠ 2) (p r : Bits) :
    scan (unaryStep second) unaryFinish (q, false) (delimit p ++ r) =
      (if decide (q = 1) = second then delimit p else []) ++
        scan (unaryStep second) unaryFinish (if q = 0 then 1 else 2, false) r := by
  induction p with
  | nil => cases second <;> simp [delimit, scan, unaryStep, hq]
  | cons b p ih =>
    by_cases hs : q = 1 <;> cases second <;> simp_all [delimit, scan, unaryStep]

private theorem unary_scan_end (second : Bool) (r : Bits) :
    scan (unaryStep second) unaryFinish (2, false) r = bitEncode palette := by
  induction r with
  | nil => rfl
  | cons b r ih => simpa [scan, unaryStep] using ih

private theorem unary_scan_edge (second : Bool) (u v : ℕ) (R : List (ℕ × ℕ)) :
    scan (unaryStep second) unaryFinish (0, false) (bitEncode (u, v, R)) =
      bitEncode (if second then v else u, palette) := by
  cases second <;>
    simp [encode_pair, unary_scan_frame _ 0 (by decide),
      unary_scan_frame _ 1 (by decide), unary_scan_end]

private def edgeStep : Fin 3 × Bool × Bool → Bool → (Fin 3 × Bool × Bool) × Bits
  | (q, payload, parity), b =>
    if q = 2 then ((2, false, !parity), [])
    else if payload then ((q, false, parity), [b])
    else if b then ((q, true, parity), [true])
    else ((if q = 0 then 1 else 2, false, false), [false])

private def edgeFinish (q : Fin 3 × Bool × Bool) : Bits := bitEncode (differences q.2.2)

private def edgeMap : Bits → Bits := frameMap edgeStep edgeFinish (0, false, false)

private theorem edge_scan_frame (q : Fin 3) (hq : q ≠ 2) (p r : Bits) :
    scan edgeStep edgeFinish (q, false, false) (delimit p ++ r) = delimit p ++
      scan edgeStep edgeFinish (if q = 0 then 1 else 2, false, false) r := by
  induction p with
  | nil => simp [delimit, scan, edgeStep, hq]
  | cons b p ih => simp [delimit, scan, edgeStep, hq, ih]

private theorem edge_scan_relation (u v : ℕ) :
    scan edgeStep edgeFinish (2, false, false) (bitEncode (cspEdgeRel u v)) =
      bitEncode (differences (decide (u = v))) := by
  by_cases h : u = v
  · simp only [cspEdgeRel, h, ↓reduceIte, decide_true]
    rfl
  · simp only [cspEdgeRel, h, ↓reduceIte, decide_false]
    rfl

private theorem edge_scan_edge (u v : ℕ) :
    scan edgeStep edgeFinish (0, false, false) (bitEncode (u, v, cspEdgeRel u v)) =
      bitEncode (u, v, differences (decide (u = v))) := by
  simp [encode_pair, edge_scan_frame 0 (by decide), edge_scan_frame 1 (by decide),
    edge_scan_relation]

private theorem unaryMap_edges (second : Bool) (es : List (ℕ × ℕ)) :
    unaryMap second (bitEncode (es.map fun e => (e.1, e.2, cspEdgeRel e.1 e.2))) =
      bitEncode (es.map fun e => (if second then e.2 else e.1, palette)) := by
  change frameMap (unaryStep second) unaryFinish (0, false)
    (((es.map fun e => (e.1, e.2, cspEdgeRel e.1 e.2)).map bitEncode).map delimit).flatten = _
  rw [frameMap_frames]
  simp only [encode_list, List.map_map, Function.comp_def, unary_scan_edge]

private theorem edgeMap_edges (es : List (ℕ × ℕ)) :
    edgeMap (bitEncode (es.map fun e => (e.1, e.2, cspEdgeRel e.1 e.2))) =
      bitEncode (es.map fun e => (e.1, e.2, differences (decide (e.1 = e.2)))) := by
  change frameMap edgeStep edgeFinish (0, false, false)
    (((es.map fun e => (e.1, e.2, cspEdgeRel e.1 e.2)).map bitEncode).map delimit).flatten = _
  rw [frameMap_frames]
  simp only [encode_list, List.map_map, Function.comp_def, edge_scan_edge]

private def rawNetwork (s : Bits) : Bits :=
  delimit (Computability.encodeNat (frameMarks (firstFrame s)).length) ++
    delimit (unaryMap false (afterFrame s) ++ unaryMap true (afterFrame s)) ++
      edgeMap (afterFrame s)

private theorem rawNetwork_graph (n : ℕ) (es : List (ℕ × ℕ)) :
    rawNetwork (bitEncode (cspOfGraph n es)) = bitEncode (network n es) := by
  have hn : (frameMarks (bitEncode (List.replicate n cspColors))).length = n := by
    change (frameMarks
      (((List.replicate n cspColors).map bitEncode).map delimit).flatten).length = n
    rw [frameMarks_frames]
    simp
  simp only [rawNetwork, cspOfGraph, encode_pair, firstFrame_delimit, afterFrame_delimit,
    unaryMap_edges, edgeMap_edges, hn]
  simp [network, encode_pair, encode_list, List.map_append, List.flatten_append,
    BinaryNatEncoding.bitEncode_nat, List.append_assoc]

private theorem polyRawNetwork : IsPolyTime rawNetwork := by
  have hc : IsPolyTime (fun s => frameMarks (firstFrame s)) :=
    polyFirstFrame.comp (polyScan _ _ _)
  have hu (b : Bool) : IsPolyTime (fun s => unaryMap b (afterFrame s)) :=
    polyAfterFrame.comp (polyFrameMap _ _ _)
  have he : IsPolyTime (fun s => edgeMap (afterFrame s)) :=
    polyAfterFrame.comp (polyFrameMap _ _ _)
  exact polyAppend (polyAppend (hc.comp polyFramedLength)
    ((polyAppend (hu false) (hu true)).comp polyDelimit)) he

private def validDomains (s : Bits) : Bool :=
  allF (fun _ p => !p.isEmpty) [] (firstFrame s)

private theorem validDomains_graph (n : ℕ) (es : List (ℕ × ℕ)) :
    validDomains (bitEncode (cspOfGraph n es)) = true := by
  simp only [validDomains, cspOfGraph, encode_pair, firstFrame_delimit]
  change allF (fun _ p => !p.isEmpty) []
    (((List.replicate n cspColors).map bitEncode).map delimit).flatten = true
  rw [allF, undelimitBlocks_flatten_delimit]
  have hp : bitEncode cspColors ≠ [] := by decide
  simp [hp]

private def rejected : TemporalConstraintSatisfactionInstance := (1, [(0, [])], [])

private def translate (s : Bits) : Bits :=
  if validDomains s then rawNetwork s else bitEncode rejected

private theorem polyTranslate : IsPolyTime translate := by
  have hv : IsPolyTime validDomains :=
    polyAllF (polyNotB (polyAfterFrame.comp polyIsEmpty)) (polyConst []) polyFirstFrame
  exact polyIte hv polyRawNetwork (polyConst _)

private theorem rejected_infeasible : ¬ TemporalConstraintSatisfactionFeasible rejected := by
  rintro ⟨X, h, _⟩
  have := h (0, []) (by simp [rejected])
  simp [InSome] at this

private theorem translate_graph (n : ℕ) (es : List (ℕ × ℕ)) :
    translate (bitEncode (cspOfGraph n es)) = bitEncode (network n es) := by
  simp only [translate, validDomains_graph, ↓reduceIte, rawNetwork_graph]

private theorem translate_noCsp : translate (bitEncode noCsp) = bitEncode rejected := by
  rfl

private theorem col3_correct (x : Bits) :
    col3Dec x = temporalConstraintSatisfactionDec (translate (reduceCsp x)) := by
  classical
  cases hd : decodeE x with
  | none =>
    have hc : col3Dec x = false := by
      simp only [col3Dec, decide_eq_false_iff_not]
      rintro ⟨n, es, hx, _, _⟩
      have := decodeE_encodeE n es
      rw [hx, hd] at this
      cases this
    simp [reduceCsp, hd, translate_noCsp, temporalConstraintSatisfactionDec,
      rejected_infeasible, hc]
  | some p =>
    obtain ⟨n, es⟩ := p
    have hx := encodeE_of_decodeE hd
    have hc : col3Dec x = decide ((∀ e ∈ es, e.1 < n ∧ e.2 < n) ∧
        (edgeGraph n es).Colorable 3) := by
      unfold col3Dec
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨n', es', hx', hb, hf⟩
        have hh := decodeE_encodeE n' es'
        rw [hx', hd] at hh
        cases Option.some.inj hh
        exact ⟨hb, hf⟩
      · rintro ⟨hb, hf⟩
        exact ⟨n, es, hx, hb, hf⟩
    rw [hc]
    simp only [reduceCsp, hd, translate_graph, temporalConstraintSatisfactionDec,
      bitDecode_bitEncode]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hb, hf⟩
      exact ⟨(network_wellFormed n es).mpr hb, (network_feasible hb).mpr hf⟩
    · rintro ⟨hw, hf⟩
      have hb := (network_wellFormed n es).mp hw
      exact ⟨hb, (network_feasible hb).mp hf⟩

end Helpers

/-- **SAT reduces to TEMPORAL CONSTRAINT SATISFACTION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying hardness: Davis, as credited in Dechter, Meiri and Pearl (1991), §4, Theorem
4.1(i), p. 73 (a reduction from 3-colouring). -/
public theorem satDec_polyManyOneRed_temporalConstraintSatisfaction :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec temporalConstraintSatisfactionDec
    := by
  refine ⟨fun x => translate (Cslib.Complexity.Karp.reduceCsp
    (Cslib.Complexity.Karp.reduceCol x)),
    (Cslib.Complexity.Karp.isPolyTime_reduceCol.comp
      Cslib.Complexity.Karp.isPolyTime_reduceCsp).comp polyTranslate, ?_⟩
  intro x
  rw [Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol, col3_correct]

end MetaMathlibExt.Complexity.NPComplete.TemporalConstraintSatisfaction
