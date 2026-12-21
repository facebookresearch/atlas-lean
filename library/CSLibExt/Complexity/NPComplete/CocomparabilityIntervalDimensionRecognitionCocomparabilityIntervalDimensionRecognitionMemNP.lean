/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CocomparabilityIntervalDimensionRecognitionDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.GetD
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck

/-!
# Cocomparability graph recognition at bounded interval dimension belongs to NP

The certificate gives integral interval endpoints for the vertices incident to edges.
Ranking the real endpoints in each coordinate bounds the certificate length. Vertices
omitted from the certificate are isolated and can be placed to the right of all the
represented intervals, in vertex order. The verifier checks the interval comparisons
with polynomial-time scans of the encoded edge and certificate lists.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CocomparabilityIntervalDimensionRecognition

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open ComplexityTheory.IsPolyTime (combine)
open Computability (decodeNat encodeNat)

private abbrev Bits := List Bool
private abbrev Endpoints := ℕ × ℕ
private abbrev Row := ℕ × List Endpoints
private abbrev Certificate := List Endpoints × List Row

/-- Endpoints at coordinate `j` in the row. Valid rows have an entry at every coordinate. -/
private def endpoints (a : Row) (j : ℕ) : Endpoints := a.2.getD j (0, 0)

private def Before (d : ℕ) (a b : Row) : Prop :=
  ∀ j : Fin d, (endpoints a j).2 < (endpoints b j).1

/-- The complement adjacency test on labels, independent of the binary vertex count. -/
private def ComplementEdge (es : List Endpoints) (u v : ℕ) : Prop :=
  u ≠ v ∧ (u, v) ∉ es ∧ (v, u) ∉ es

private theorem compl_adj_iff (i : CocomparabilityIntervalDimensionRecognitionInstance)
    (u v : Fin i.1) : (Graph i)ᶜ.Adj u v ↔ ComplementEdge i.2 u.val v.val := by
  rw [SimpleGraph.compl_adj]
  change u ≠ v ∧ ¬ (u ≠ v ∧ ((u.val, v.val) ∈ i.2 ∨ (v.val, u.val) ∈ i.2)) ↔ _
  simp only [ComplementEdge, Fin.ne_iff_vne]
  tauto

/-- Every input edge is covered, and the rows realize the complement by interval comparison. -/
private structure ValidRows (d : ℕ) (es : List Endpoints) (rows : List Row) : Prop where
  cover : ∀ e ∈ es, (∃ a ∈ rows, a.1 = e.1) ∧ (∃ a ∈ rows, a.1 = e.2)
  intervals : ∀ a ∈ rows, a.2.length = d ∧ ∀ p ∈ a.2, p.1 ≤ p.2
  compare : ∀ a ∈ rows, ∀ b ∈ rows,
    ComplementEdge es a.1 b.1 ↔ Before d a b ∨ Before d b a

private theorem endpoint_mem {d : ℕ} {a : Row} (ha : a.2.length = d) (j : Fin d) :
    endpoints a j ∈ a.2 := by
  have hj : j.val < a.2.length := ha ▸ j.isLt
  rw [endpoints, List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

private theorem feasible_of_rows {i : CocomparabilityIntervalDimensionRecognitionInstance}
    {d : ℕ} (hd : 0 < d) {rows : List Row} (hv : ValidRows d i.2 rows) :
    CocomparabilityIntervalDimensionRecognitionFeasible d i := by
  classical
  let Present (v : Fin i.1) := ∃ a ∈ rows, a.1 = v.val
  let row (v : Fin i.1) : Row := if h : Present v then h.choose else (v.val, [])
  have hr (v : Fin i.1) (h : Present v) : row v ∈ rows ∧ (row v).1 = v.val := by
    simpa only [row, dite_eq_left h] using h.choose_spec
  let top (j : Fin d) := (Finset.univ.sup fun v : Fin i.1 => (endpoints (row v) j).2) + 1
  have htop (j : Fin d) (v : Fin i.1) : (endpoints (row v) j).2 < top j :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun v : Fin i.1 => (endpoints (row v) j).2)
      (Finset.mem_univ v))
  let lo (j : Fin d) (v : Fin i.1) :=
    if Present v then (endpoints (row v) j).1 else top j + v.val
  let hi (j : Fin d) (v : Fin i.1) :=
    if Present v then (endpoints (row v) j).2 else top j + v.val
  have hle (j : Fin d) (v : Fin i.1) : lo j v ≤ hi j v := by
    by_cases h : Present v
    · have hp := hv.intervals _ (hr v h).1
      simpa only [lo, hi, ite_eq_left h] using hp.2 _ (endpoint_mem hp.1 j)
    · simp [lo, hi, h]
  let r (u v : Fin i.1) := ∀ j : Fin d, hi j u < lo j v
  refine ⟨r, {
    irrefl := fun v h => (not_lt_of_ge (hle ⟨0, hd⟩ v)) (h ⟨0, hd⟩)
    trans := fun u v w huv hvw j => (huv j).trans_le ((hle j v).trans (hvw j).le) }, ?_,
    d, le_rfl, fun j v => (lo j v : ℝ), fun j v => (hi j v : ℝ),
    fun j v => Nat.cast_le.mpr (hle j v), fun u v => ?_⟩
  · intro u v
    rw [compl_adj_iff]
    have cover {u v : Fin i.1} (hm : (u.val, v.val) ∈ i.2) : Present u ∧ Present v :=
      hv.cover _ hm
    have mixed {u v : Fin i.1} (hu : Present u) (hvn : ¬ Present v) : r u v := by
      intro j
      simp only [hi, lo, ite_eq_left hu, ite_eq_right hvn]
      exact (htop j u).trans_le (Nat.le_add_right _ _)
    have absent {u v : Fin i.1} (hu : ¬ Present u) (hv' : ¬ Present v)
        (hlt : u.val < v.val) : r u v := by
      intro j
      simp [hi, lo, hu, hv', hlt]
    have distinct : r u v ∨ r v u → u.val ≠ v.val := by
      rintro hh he
      have huv : u = v := Fin.ext he
      subst v
      exact (not_lt_of_ge (hle ⟨0, hd⟩ u)) ((hh.elim id id) ⟨0, hd⟩)
    by_cases hu : Present u <;> by_cases hv' : Present v
    · simpa only [r, hi, lo, ite_eq_left hu, ite_eq_left hv', Before, (hr u hu).2, (hr v hv').2]
        using hv.compare _ (hr u hu).1 _ (hr v hv').1
    · have h₁ : (u.val, v.val) ∉ i.2 := fun h => hv' (cover h).2
      have h₂ : (v.val, u.val) ∉ i.2 := fun h => hv' (cover h).1
      exact ⟨fun _ => Or.inl (mixed hu hv'), fun h => ⟨distinct h, h₁, h₂⟩⟩
    · have h₁ : (u.val, v.val) ∉ i.2 := fun h => hu (cover h).1
      have h₂ : (v.val, u.val) ∉ i.2 := fun h => hu (cover h).2
      exact ⟨fun _ => Or.inr (mixed hv' hu), fun h => ⟨distinct h, h₁, h₂⟩⟩
    · have h₁ : (u.val, v.val) ∉ i.2 := fun h => hu (cover h).1
      have h₂ : (v.val, u.val) ∉ i.2 := fun h => hu (cover h).2
      exact ⟨fun h => (lt_or_gt_of_ne h.1).imp (absent hu hv') (absent hv' hu),
        fun h => ⟨distinct h, h₁, h₂⟩⟩
  · simp only [r, Nat.cast_lt]

/-- Vertices occurring in the input, with repetitions allowed. -/
private def incident (i : CocomparabilityIntervalDimensionRecognitionInstance) : List (Fin i.1) :=
  (i.2.flatMap fun e => [e.1, e.2]).filterMap fun v =>
    if h : v < i.1 then some ⟨v, h⟩ else none

private theorem incident_length (i : CocomparabilityIntervalDimensionRecognitionInstance) :
    (incident i).length ≤ 2 * i.2.length := by
  unfold incident
  refine (List.length_filterMap_le _ _).trans ?_
  simp [List.length_flatMap, Nat.mul_comm]

private theorem incident_mem {i : CocomparabilityIntervalDimensionRecognitionInstance}
    {v : Fin i.1} (hv : ∃ e ∈ i.2, v.val = e.1 ∨ v.val = e.2) : v ∈ incident i := by
  apply List.mem_filterMap.mpr
  refine ⟨v.val, List.mem_flatMap.mpr ?_, by simp [v.isLt]⟩
  obtain ⟨e, he, h⟩ := hv
  exact ⟨e, he, by simpa using h⟩

private theorem rows_of_feasible {d : ℕ} {i : CocomparabilityIntervalDimensionRecognitionInstance}
    (hw : WellFormed i) (hf : CocomparabilityIntervalDimensionRecognitionFeasible d i) :
    ∃ rows : List Row, ValidRows d i.2 rows ∧ rows.length ≤ 2 * i.2.length ∧
      ∀ a ∈ rows, a.1 < i.1 ∧
        ∀ p ∈ a.2, p.1 < 4 * i.2.length ∧ p.2 < 4 * i.2.length := by
  classical
  obtain ⟨r, hr, hc, k, hk, low, high, hle, hiff⟩ := hf
  by_cases hzero : k = 0
  · have empty (v : Fin i.1) : False := hr.irrefl v
      ((hiff v v).2 fun j => by have hj := j.isLt; omega)
    refine ⟨[], ⟨?_, by simp, by simp⟩, by simp, by simp⟩
    intro e he
    exact (empty ⟨e.1, (hw.2 e he).1⟩).elim
  have hkpos : 0 < k := Nat.pos_of_ne_zero hzero
  let idx (j : Fin d) : Fin k := if h : j.val < k then ⟨j.val, h⟩ else ⟨0, hkpos⟩
  have hidx (j : Fin k) : idx (Fin.castLE hk j) = j := by
    simp [idx, j.isLt]
  let S (j : Fin k) : Finset ℝ :=
    (((incident i).map (low j)) ++ ((incident i).map (high j))).toFinset
  have hcard (j : Fin k) : (S j).card ≤ 4 * i.2.length := by
    have h := List.toFinset_card_le (((incident i).map (low j)) ++ ((incident i).map (high j)))
    simp only [List.length_append, List.length_map] at h
    have := incident_length i
    exact h.trans (by omega)
  let rank (j : Fin k) := ((S j).orderIsoOfFin rfl).symm
  let L (j : Fin k) (v : {v // v ∈ incident i}) : S j :=
    ⟨low j v, by
      simp only [S, List.mem_toFinset, List.mem_append]
      exact Or.inl (List.mem_map_of_mem v.property)⟩
  let H (j : Fin k) (v : {v // v ∈ incident i}) : S j :=
    ⟨high j v, by
      simp only [S, List.mem_toFinset, List.mem_append]
      exact Or.inr (List.mem_map_of_mem v.property)⟩
  let entry (v : {v // v ∈ incident i}) (j : Fin d) : Endpoints :=
    ((rank (idx j) (L (idx j) v)).val, (rank (idx j) (H (idx j) v)).val)
  let row (v : {v // v ∈ incident i}) : Row := (v.val.val, List.ofFn (entry v))
  have hentry (v : {v // v ∈ incident i}) (j : Fin d) : endpoints (row v) j = entry v j := by
    have hj : j.val < (row v).2.length := by simp [row]
    rw [endpoints, List.getD_eq_getElem _ _ hj]
    simp [row]
  have before (u v : {v // v ∈ incident i}) : Before d (row u) (row v) ↔ r u v := by
    simp only [Before, hentry, entry]
    rw [hiff]
    constructor
    · intro h j
      have hh := h (Fin.castLE hk j)
      rw [hidx] at hh
      exact (rank j).lt_iff_lt.mp hh
    · intro h j
      exact (rank (idx j)).lt_iff_lt.mpr (h (idx j))
  refine ⟨(incident i).attach.map row, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro e he
    obtain ⟨h₁, h₂, _, _⟩ := hw.2 e he
    let u : Fin i.1 := ⟨e.1, h₁⟩
    let v : Fin i.1 := ⟨e.2, h₂⟩
    exact ⟨⟨row ⟨u, incident_mem ⟨e, he, Or.inl rfl⟩⟩, List.mem_map_of_mem (by simp), rfl⟩,
      ⟨row ⟨v, incident_mem ⟨e, he, Or.inr rfl⟩⟩, List.mem_map_of_mem (by simp), rfl⟩⟩
  · intro a ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    refine ⟨by simp [row], ?_⟩
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact (rank (idx j)).le_iff_le.mpr (hle (idx j) v)
  · intro a ha b hb
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
    rw [before, before]
    exact (compl_adj_iff i u.val v.val).symm.trans (hc u v)
  · simpa using incident_length i
  · intro a ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    refine ⟨v.val.isLt, fun p hp => ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨(rank (idx j) (L (idx j) v)).isLt.trans_le (hcard _),
      (rank (idx j) (H (idx j) v)).isLt.trans_le (hcard _)⟩

/-! ### Checking the certificate on bitstrings -/

/-- Pack two raw fields so the first can be recovered without decoding the second. -/
private abbrev pack (a b : Bits) : Bits := delimit a ++ b

/-- Read the numerical labels of a raw pair. -/
private def numbers (p : Bits) : Endpoints :=
  (decodeNat (firstFrame p), decodeNat (afterFrame p))

private theorem numbers_eq {x : Bits} {p : Endpoints} (hx : bitDecode x = some p) :
    numbers x = p :=
  Prod.ext (Option.some.inj (decode_pair_fields hx).1) (Option.some.inj (decode_pair_fields hx).2)

private def key (x : Bits) : ℕ := decodeNat (firstFrame x)

private theorem key_eq {x : Bits} {a : Row} (hx : bitDecode x = some a) : key x = a.1 :=
  Option.some.inj (decode_pair_fields hx).1

private def hasLabel (v a : Bits) : Bool := decide (decodeNat v = key a)

private def covers (rows e : Bits) : Bool :=
  anyF hasLabel (firstFrame e) rows && anyF hasLabel (afterFrame e) rows

private theorem covers_iff {rows e : Bits} {L : List Row} {p : Endpoints}
    (hl : bitDecode rows = some L) (hp : bitDecode e = some p) :
    covers rows e ↔ (∃ a ∈ L, a.1 = p.1) ∧ (∃ a ∈ L, a.1 = p.2) := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
  unfold covers
  rw [anyF_decode (Q := fun a => decide (p.1 = a.1)) hl
        (fun a b ha => by rw [hasLabel, key_eq ha, Option.some.inj h₁]),
      anyF_decode (Q := fun a => decide (p.2 = a.1)) hl
        (fun a b ha => by rw [hasLabel, key_eq ha, Option.some.inj h₂])]
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq,
    eq_comm (a := p.1), eq_comm (a := p.2)]

private def validInterval (_ p : Bits) : Bool := !(decide ((numbers p).2 < (numbers p).1))

private def rowCheck (d : ℕ) (a : Bits) : Bool :=
  frameCountEq (encodeNat d) (afterFrame a) && allF validInterval [] (afterFrame a)

private theorem rowCheck_iff {d : ℕ} {a : Bits} {A : Row} (ha : bitDecode a = some A) :
    rowCheck d a ↔ A.2.length = d ∧ ∀ p ∈ A.2, p.1 ≤ p.2 := by
  have hc := (decode_pair_fields ha).2
  unfold rowCheck
  rw [frameCountEq_decode hc,
    allF_decode (Q := fun p => !decide (p.2 < p.1)) hc
      (fun _ _ hp => by rw [validInterval, numbers_eq hp])]
  simp [Computability.decode_encodeNat, List.all_eq_true, not_lt]

private def precedes (_ a b : Bits) : Bool := decide ((numbers a).2 < (numbers b).1)

private def before (a b : Bits) : Bool := all2 precedes [] (afterFrame a) (afterFrame b)

private theorem before_iff {d : ℕ} {a b : Bits} {A B : Row}
    (ha : bitDecode a = some A) (hb : bitDecode b = some B)
    (hA : A.2.length = d) (hB : B.2.length = d) :
    before a b ↔ Before d A B := by
  unfold before
  rw [all2_decode (Q := fun p q => decide (p.2 < q.1))
    (decode_pair_fields ha).2 (decode_pair_fields hb).2
    (fun _ _ _ _ h₁ h₂ => by rw [precedes, numbers_eq h₁, numbers_eq h₂])]
  simp only [hA, hB, decide_true, Bool.true_and, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h j
    have hj : j.val < (A.2.zip B.2).length := by simp [List.length_zip, hA, hB]
    have ht := h _ (List.getElem_mem hj)
    simpa [List.getElem_zip, endpoints, List.getD_eq_getElem, hA, hB, j.isLt] using ht
  · intro h p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    have hj' : j < d := by simpa [List.length_zip, hA, hB] using hj
    simpa [List.getElem_zip, endpoints, List.getD_eq_getElem, hA, hB, hj'] using h ⟨j, hj'⟩

/-- The unordered matching test for the pair of vertex labels. -/
private def matchesEdge (p e : Bits) : Bool :=
  decide (numbers p = numbers e) || decide (numbers p = (numbers e).swap)

private def compareRows (es a b : Bits) : Bool :=
  let labelPair := pack (firstFrame a) (firstFrame b)
  let nonedge := !(decide (key a = key b) || anyF matchesEdge labelPair es)
  nonedge == (before a b || before b a)

private theorem compareRows_iff {d : ℕ} {es a b : Bits} {E : List Endpoints} {A B : Row}
    (he : bitDecode es = some E) (ha : bitDecode a = some A) (hb : bitDecode b = some B)
    (hA : A.2.length = d) (hB : B.2.length = d) :
    compareRows es a b ↔ (ComplementEdge E A.1 B.1 ↔ Before d A B ∨ Before d B A) := by
  have e₁ : key a = A.1 := key_eq ha
  have e₂ : key b = B.1 := key_eq hb
  have hmatch : anyF matchesEdge (pack (firstFrame a) (firstFrame b)) es =
      E.any (fun p => decide ((A.1, B.1) = p) || decide ((A.1, B.1) = p.swap)) := by
    apply anyF_decode he
    intro e p hp
    have hlabel : numbers (pack (firstFrame a) (firstFrame b)) = (A.1, B.1) := by
      simpa only [numbers, firstFrame_delimit, afterFrame_delimit, Prod.mk.injEq, key] using
        And.intro e₁ e₂
    simp only [matchesEdge, hlabel, numbers_eq hp]
  have hmem : (E.any (fun p => decide ((A.1, B.1) = p) ||
      decide ((A.1, B.1) = p.swap))) = true ↔ ((A.1, B.1) ∈ E ∨ (B.1, A.1) ∈ E) := by
    simp only [List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨p, hp, h | h⟩
      · exact Or.inl (by rwa [h])
      · have hs : (B.1, A.1) = p := by simpa using congrArg Prod.swap h
        exact Or.inr (by rwa [hs])
    · rintro (h | h)
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr rfl⟩
  have hn : (!(decide (key a = key b) || anyF matchesEdge (pack (firstFrame a) (firstFrame b)) es))
      = true ↔ ComplementEdge E A.1 B.1 := by
    rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.or_eq_true, decide_eq_true_eq,
      hmatch, hmem, e₁, e₂]
    unfold ComplementEdge
    tauto
  rw [compareRows, beq_iff_eq, Bool.eq_iff_iff, hn, Bool.or_eq_true,
    before_iff ha hb hA hB, before_iff hb ha hB hA]

private def checkRows (d : ℕ) (es rows : Bits) : Bool :=
  allF covers rows es && allF (fun _ a => rowCheck d a) [] rows &&
    allF (fun c a => allF (fun p b => compareRows (firstFrame p) (afterFrame p) b)
      (pack (firstFrame c) a) (afterFrame c)) (pack es rows) rows

private theorem checkRows_iff {d : ℕ} {es rows : Bits} {E : List Endpoints} {L : List Row}
    (he : bitDecode es = some E) (hl : bitDecode rows = some L) :
    checkRows d es rows ↔ ValidRows d E L := by
  classical
  unfold checkRows
  rw [allF_decode (Q := fun e => decide ((∃ a ∈ L, a.1 = e.1) ∧ (∃ a ∈ L, a.1 = e.2)))
    he (fun _ _ h => Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using covers_iff hl h)),
    allF_decode (Q := fun a => decide (a.2.length = d ∧ ∀ p ∈ a.2, p.1 ≤ p.2))
      hl (fun _ _ h => Bool.eq_iff_iff.mpr (by
        simpa only [decide_eq_true_eq] using rowCheck_iff h))]
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  have compare (hi : ∀ a ∈ L, a.2.length = d ∧ ∀ p ∈ a.2, p.1 ≤ p.2) :
      allF (fun c a => allF (fun p b => compareRows (firstFrame p) (afterFrame p) b)
        (pack (firstFrame c) a) (afterFrame c)) (pack es rows) rows = true ↔
        ∀ a ∈ L, ∀ b ∈ L, ComplementEdge E a.1 b.1 ↔ Before d a b ∨ Before d b a := by
    -- The outer list comparison only visits rows in the decoded list.
    obtain ⟨raws, hraw, hrel⟩ : ∃ raws, undelimitBlocks rows = some raws ∧
        List.Forall₂ (fun b a => bitDecode b = some a) raws L := by
      change (undelimitBlocks rows).bind (List.mapM bitDecode) = some L at hl
      obtain ⟨raws, hraw, hm⟩ := Option.bind_eq_some_iff.mp hl
      exact ⟨raws, hraw, List.mapM_eq_some_iff_forall₂.mp hm⟩
    have transport {P : Bits → Prop} {Q : Row → Prop}
        (h : ∀ x a, bitDecode x = some a → a ∈ L → (P x ↔ Q a)) :
        (∀ x ∈ raws, P x) ↔ ∀ a ∈ L, Q a := by
      clear hi hl hraw
      induction hrel with
      | nil => simp
      | @cons x a xs as hd _ ih =>
        simp only [List.forall_mem_cons]
        rw [h x a hd (by simp)]
        rw [ih (fun b c hb hc => h b c hb (by simp [hc]))]
    simp only [allF, hraw, firstFrame_delimit, afterFrame_delimit, List.all_eq_true]
    apply transport
    intro a A ha hA
    apply transport
    intro b B hb hB
    exact compareRows_iff he ha hb (hi A hA).1 (hi B hB).1
  exact ⟨fun ⟨⟨hc, hi⟩, hp⟩ => ⟨hc, hi, (compare hi).1 hp⟩,
    fun h => ⟨⟨h.cover, h.intervals⟩, (compare h.intervals).2 h.compare⟩⟩

/-- The coloring checker enforces edge-list well-formedness. Its color bound is the vertex count. -/
private def verify (d : ℕ) (q : Bits × Bits) : Bool :=
  let n := firstFrame q.1
  let es := afterFrame q.1
  (bitDecode (α := CocomparabilityIntervalDimensionRecognitionInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    GraphColoring.Verification.gcCheck (pack n (pack es n)) (firstFrame q.2) &&
    checkRows d es (afterFrame q.2)

private theorem verify_iff {d n : ℕ} {x w : Bits} {E colors : List Endpoints} {L : List Row}
    (hx : bitDecode x = some (n, E)) (hw : bitDecode w = some (colors, L)) :
    verify d (x, w) ↔ GraphColoring.Verification.ok n n E colors ∧ ValidRows d E L := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  obtain ⟨hc, hl⟩ := decode_pair_fields hw
  have hgraph : bitDecode (α := GraphColoring.GraphColoringInstance)
      (pack (firstFrame x) (pack (afterFrame x) (firstFrame x))) = some (n, E, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      hn, he, Option.bind_some, Option.map_some]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    GraphColoring.Verification.gcCheck, hgraph, hc, checkRows_iff he hl]


private theorem polyCovers : IsPolyTime fun s => covers (firstFrame s) (afterFrame s) := by
  have h : IsPolyTime fun s => decide (decodeNat (firstFrame s) = key (afterFrame s)) :=
    polyNatEq polyFirstFrame (polyAfterFrame.comp polyFirstFrame)
  exact combine Bool.and (polyAnyF h (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)
    (polyAnyF h (polyAfterFrame.comp polyAfterFrame) polyFirstFrame)

private theorem polyRowCheck (d : ℕ) : IsPolyTime fun s => rowCheck d (afterFrame s) := by
  have h := polyAfterFrame.comp polyAfterFrame
  exact combine Bool.and (polyFrameCountEq (polyConst (encodeNat d)) h)
    (polyAllF (P := validInterval)
      (polyNotB (polyNatLt h (polyAfterFrame.comp polyFirstFrame))) (polyConst []) h)

private theorem polyBefore {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => before (a s) (b s) := by
  apply polyAll2 (P := precedes) _ (polyConst []) (ha.comp polyAfterFrame)
    (hb.comp polyAfterFrame)
  exact polyNatLt ((polyAfterFrame.comp polyFirstFrame).comp polyAfterFrame)
    ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)

private theorem polyMatches : IsPolyTime fun s => matchesEdge (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  simp only [matchesEdge, numbers, Prod.swap_prod_mk, Prod.mk.injEq, Bool.decide_and]
  exact combine Bool.or
    (combine Bool.and (polyNatEq (f.comp f) (g.comp f)) (polyNatEq (f.comp g) (g.comp g)))
    (combine Bool.and (polyNatEq (f.comp f) (g.comp g)) (polyNatEq (f.comp g) (g.comp f)))

private theorem polyCompareRows :
    IsPolyTime fun s => compareRows (firstFrame (firstFrame s))
      (afterFrame (firstFrame s)) (afterFrame s) := by
  have he := polyFirstFrame.comp polyFirstFrame
  have ha := polyFirstFrame.comp polyAfterFrame
  have hb := polyAfterFrame
  have hkeyA := ha.comp polyFirstFrame
  have hkeyB := hb.comp polyFirstFrame
  exact combine (· == ·)
    (polyNotB (combine Bool.or (polyNatEq hkeyA hkeyB)
      (polyAnyF polyMatches (polyPack hkeyA hkeyB) he)))
    (combine Bool.or (polyBefore ha hb) (polyBefore hb ha))

private theorem polyCheckRows (d : ℕ) {e rows : Bits → Bits}
    (he : IsPolyTime e) (hr : IsPolyTime rows) :
    IsPolyTime fun s => checkRows d (e s) (rows s) := by
  have both : IsPolyTime fun s =>
      allF (fun p b => compareRows (firstFrame p) (afterFrame p) b)
        (pack (firstFrame (firstFrame s)) (afterFrame s)) (afterFrame (firstFrame s)) :=
    polyAllF polyCompareRows
      (polyPack (polyFirstFrame.comp polyFirstFrame) polyAfterFrame)
      (polyFirstFrame.comp polyAfterFrame)
  exact combine Bool.and (combine Bool.and (polyAllF polyCovers hr he)
    (polyAllF (polyRowCheck d) (polyConst []) hr)) (polyAllF both (polyPack he hr) hr)

private theorem polyVerify (d : ℕ) : IsPolyTime (verify d) := by
  have hU : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hU
  have hw := polyAfterFrame.comp hU
  have hn := hx.comp polyFirstFrame
  have he := hx.comp polyAfterFrame
  have hcolors := hw.comp polyFirstFrame
  have hrows := hw.comp polyAfterFrame
  have pairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi := polyDecodable_prod polyDecodable_nat pairs
  have hc := polyDecodable_prod pairs (polyDecodable_list hi)
  have hg := (StreamScan.polyPair (polyPack hn (polyPack he hn)) hcolors).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) hg)
    (polyCheckRows d he hrows)
  apply polyFromRaw h
  rintro ⟨x, w⟩
  have enc : bitEncode (x, w) = pack (bitEncode x) (bitEncode w) := rfl
  simp only [enc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### Certificate length -/

private theorem row_length_bound (d m : ℕ) (rows : List Row)
    (hi : ∀ a ∈ rows, a.2.length = d)
    (hb : ∀ a ∈ rows, a.1.size ≤ m ∧ ∀ p ∈ a.2, p.1 < 4 * m ∧ p.2 < 4 * m) :
    (bitEncode rows).length ≤ rows.length * (4 * m + 2 * d * (24 * m + 3) + 3) := by
  induction rows with
  | nil =>
    change 0 ≤ 0 * _
    exact Nat.zero_le _
  | cons a rows ih =>
    have ha := hb a List.mem_cons_self
    have len := GraphColoring.Verification.witness_length_le a.2 (4 * m) ha.2
    rw [hi a List.mem_cons_self, ← Nat.mul_assoc 6 4 m] at len
    change (bitEncode a.2).length ≤ d * (24 * m + 3) at len
    have ht := ih (fun b hb => hi b (List.mem_cons_of_mem _ hb))
      (fun b hc => hb b (List.mem_cons_of_mem _ hc))
    change (pack (pack (bitEncode a.1) (bitEncode a.2)) (bitEncode rows)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_cons, Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_one, Nat.one_mul] at *
    omega

private theorem certificate_length {x : Bits} {n d : ℕ} {es cs : List Endpoints} {rows : List Row}
    (hx : bitDecode x = some (n, es)) (hv : ValidRows d es rows)
    (hr : rows.length ≤ 2 * es.length)
    (ha : ∀ a ∈ rows, a.1 < n ∧ ∀ p ∈ a.2, p.1 < 4 * es.length ∧ p.2 < 4 * es.length)
    (hc : cs.length = es.length) (hb : ∀ c ∈ cs, c.1 < 2 * es.length ∧ c.2 < 2 * es.length) :
    (bitEncode (cs, rows)).length ≤ (128 * (d + 1)) * (x.length + 1) ^ 2 := by
  have hm := decoded_snd_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    have hn' : decodeNat p = n := Option.some.inj hp
    have hnorm := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hn',
      BinaryNatEncoding.length_encodeNat] at hnorm
    simp only [List.length_append, length_delimit]
    omega
  let m := x.length + 1
  have hcs : (bitEncode cs).length ≤ m * (12 * m + 3) := by
    apply (GraphColoring.Verification.witness_length_le cs (2 * m) ?_).trans
    · exact Nat.mul_le_mul (by omega) (by dsimp [m]; omega)
    · intro c hc'
      obtain ⟨h₁, h₂⟩ := hb c hc'
      dsimp [m]
      omega
  have hrows : (bitEncode rows).length ≤ (2 * m) * (4 * m + 2 * d * (24 * m + 3) + 3) := by
    apply (row_length_bound d m rows (fun a ha => (hv.intervals a ha).1) ?_).trans
    · exact Nat.mul_le_mul_right _ (by dsimp [m]; omega)
    · intro a ha'
      have h := ha a ha'
      refine ⟨(Nat.size_le_size h.1.le).trans hn, fun p hp => ?_⟩
      obtain ⟨h₁, h₂⟩ := h.2 p hp
      dsimp [m]
      omega
  change (pack (bitEncode cs) (bitEncode rows)).length ≤ (128 * (d + 1)) * m ^ 2
  rw [List.length_append, length_delimit]
  have hmpos : 1 ≤ m := by dsimp [m]; omega
  have hm2 : m ≤ m * m := by simpa using Nat.mul_le_mul_left m hmpos
  have hdm : d * m ≤ d * (m * m) := Nat.mul_le_mul_left d hm2
  nlinarith [show 1 ≤ m * m from hmpos.trans hm2]

/-- **RECOGNITION OF CO-COMPARABILITY GRAPHS OF POSETS OF INTERVAL DIMENSION AT MOST `d` belongs
to NP for every fixed `d ≥ 3`.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem cocomparabilityIntervalDimensionRecognition_mem_NP (d : ℕ) (_hd : 3 ≤ d) :
    cocomparabilityIntervalDimensionRecognitionDec d ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C (128 * (d + 1)) * (Polynomial.X + 1) ^ 2, verify d, polyVerify d, ?_⟩
  intro x
  unfold cocomparabilityIntervalDimensionRecognitionDec
  cases hx : bitDecode (α := CocomparabilityIntervalDimensionRecognitionInstance) x with
  | none => simp [verify, hx]
  | some i =>
    obtain ⟨n, es⟩ := i
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      have identityColoring : GraphColoring.GraphColoringFeasible (n, es, n) :=
        ⟨SimpleGraph.Coloring.mk id (fun h => h.1)⟩
      obtain ⟨cs, hcheck, hc, hb⟩ :=
        GraphColoring.Verification.complete (n := n) (es := es) hw identityColoring
      obtain ⟨rows, hv, hr, ha⟩ := rows_of_feasible hw hf
      refine ⟨bitEncode (cs, rows), ?_, (verify_iff hx (bitDecode_bitEncode _)).2 ⟨hcheck, hv⟩⟩
      simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using
        certificate_length hx hv hr ha hc hb
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at h
      | some cert =>
        obtain ⟨cs, rows⟩ := cert
        obtain ⟨hgraph, hrows⟩ := (verify_iff hx hw).1 h
        exact ⟨(GraphColoring.Verification.sound hgraph).1,
          feasible_of_rows (by omega) hrows⟩

end MetaMathlibExt.Complexity.NPComplete.CocomparabilityIntervalDimensionRecognition
