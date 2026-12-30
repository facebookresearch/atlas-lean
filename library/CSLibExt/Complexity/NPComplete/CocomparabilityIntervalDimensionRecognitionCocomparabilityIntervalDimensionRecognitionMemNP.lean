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
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.GetD
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Tactic.Tauto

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

open BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.NPComplete.DecodedInputTests
open GraphColoring.Verification (ok complete sound witness_length_le)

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

/-! ### Checking the certificate on decoded inputs -/

-- The dimension is fixed, so the verifier can scan a constant list of coordinates.
private theorem checksBefore {α : Type} [BitstringEncoding α] {a b : α → Row} (d : ℕ)
    (ha : Decoded.Readable a) (hb : Decoded.Readable b) :
    Checks (fun x => Before d (a x) (b x)) := by
  have hj : Decoded.Readable (fun z : α × ℕ => z.2) := Decoded.Readable.input.snd
  have h := Checks.all (p := fun x j => (endpoints (a x) j).2 < (endpoints (b x) j).1)
    (Reads.const (List.range d))
    (Checks.lt (ha.snd.lift.get hj (0, 0)).snd (hb.snd.lift.get hj (0, 0)).fst)
  simpa only [Before, Fin.forall_iff, List.mem_range] using h

private theorem checksRows {α : Type} [BitstringEncoding α] {es : α → List Endpoints}
    {rows : α → List Row} (d : ℕ) (he : Reads es) (hr : Reads rows) :
    Checks (fun x => ValidRows d (es x) (rows x)) := by
  have valid (E : List Endpoints) (L : List Row) : ValidRows d E L ↔
      (∀ e ∈ E, (∃ a ∈ L, a.1 = e.1) ∧ (∃ a ∈ L, a.1 = e.2)) ∧
      (∀ a ∈ L, a.2.length = d ∧ ∀ p ∈ a.2, p.1 ≤ p.2) ∧
      ∀ a ∈ L, ∀ b ∈ L, ComplementEdge E a.1 b.1 ↔ Before d a b ∨ Before d b a :=
    ⟨fun h => ⟨h.cover, h.intervals, h.compare⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  simp only [valid]
  apply Checks.and
  · apply Checks.all he
    exact (Checks.any hr.lift (Checks.eq Reads.self.snd.fst Reads.self.fst.snd.fst)).and
      (Checks.any hr.lift (Checks.eq Reads.self.snd.fst Reads.self.fst.snd.snd))
  apply Checks.and
  · apply Checks.all hr
    apply Checks.and (Checks.lengthEq Reads.self.snd.snd (Reads.const d))
    apply Checks.all Reads.self.snd.snd
    exact Decoded.Test.le Decoded.Readable.input.snd.fst Decoded.Readable.input.snd.snd
  apply Checks.all hr
  apply Checks.all hr.lift
  have a : Reads (fun z : (α × Row) × Row => z.1.2) := Reads.self.fst.snd
  have b : Reads (fun z : (α × Row) × Row => z.2) := Reads.self.snd
  have nonedge := (Checks.eq a.fst b.fst).not.and
    ((Checks.edge he.lift.lift a.fst b.fst).not.and (Checks.edge he.lift.lift b.fst a.fst).not)
  have comparable := (checksBefore d a b).or (checksBefore d b a)
  simp only [iff_iff_implies_and_implies]
  exact (nonedge.imp comparable).and (comparable.imp nonedge)

/-- **RECOGNITION OF CO-COMPARABILITY GRAPHS OF POSETS OF INTERVAL DIMENSION AT MOST `d` belongs
to NP for every fixed `d ≥ 3`.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem cocomparabilityIntervalDimensionRecognition_mem_NP (d : ℕ) (_hd : 3 ≤ d) :
    cocomparabilityIntervalDimensionRecognitionDec d ∈ Cslib.Complexity.NP := by
  classical
  have pairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi := polyDecodable_prod polyDecodable_nat pairs
  have hc : PolyDecodable Certificate := polyDecodable_prod pairs (polyDecodable_list hi)
  let bound (m : Polynomial ℕ) := Decoded.pairSize (m * (6 * (2 * m) + 3))
    (Decoded.listSize (2 * m) (Decoded.pairSize (m + 1) (Polynomial.C d * (6 * (4 * m) + 3))))
  refine mem_NP_of_checks
    (good := fun i => WellFormed i ∧ CocomparabilityIntervalDimensionRecognitionFeasible d i)
    (check := fun i c => ok i.1 i.1 i.2 c.1 = true ∧ ValidRows d i.2 c.2)
    hi hc (bound Polynomial.X) (fun x => ?_) ?_ (fun i c h => ?_) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := CocomparabilityIntervalDimensionRecognitionInstance) x <;>
      simp [cocomparabilityIntervalDimensionRecognitionDec, hx]
  · exact (Checks.colour Reads.self.fst.fst Reads.self.fst.snd Reads.self.snd.fst).and
      (checksRows d Reads.self.fst.snd Reads.self.snd.snd)
  · exact ⟨(sound h.1).1, feasible_of_rows (by omega) h.2⟩
  · have identityColoring : GraphColoring.GraphColoringFeasible (i.1, i.2, i.1) :=
      ⟨SimpleGraph.Coloring.mk id (fun h => h.1)⟩
    obtain ⟨cs, hcheck, hc, hb⟩ := complete (n := i.1) (es := i.2) hg.1 identityColoring
    obtain ⟨rows, hv, hr, ha⟩ := rows_of_feasible hg.1 hg.2
    refine ⟨(cs, rows), ⟨hcheck, hv⟩, ?_⟩
    have hm := decoded_snd_list_length_le hx
    have hn : i.1.size ≤ x.length + 1 := by
      rw [← (Option.some.inj (decode_pair_fields hx).1 : decodeNat (firstFrame x) = i.1),
        ← BinaryNatEncoding.length_encodeNat,
        ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
      exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans (by
        have := length_frames x; omega)
    have hcs := witness_length_le cs (2 * i.2.length) hb
    rw [hc] at hcs
    have hrows := Decoded.list_bound hr (a := Decoded.pairSize (x.length + 1)
        (d * (6 * (4 * i.2.length) + 3))) fun a h => by
      have hp := witness_length_le a.2 (4 * i.2.length) (ha a h).2
      rw [(hv.intervals a h).1] at hp
      refine Decoded.pair_bound ?_ hp
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le_size (ha a h).1.le).trans hn
    apply (Decoded.pair_bound hcs hrows).trans
    simp only [bound, Decoded.pairSize, Decoded.listSize, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_ofNat, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    gcongr

end MetaMathlibExt.Complexity.NPComplete.CocomparabilityIntervalDimensionRecognition
