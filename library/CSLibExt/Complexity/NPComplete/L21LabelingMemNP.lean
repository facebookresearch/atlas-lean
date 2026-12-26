/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.L21LabelingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.Linarith

/-!
# L(2,1)-LABELING belongs to NP

The first part of the certificate is an ordinary GRAPH COLORING certificate on the very same
input. Its verifier checks the edge list, including the absence of duplicate and reversed edges.
Halving the labels and rounding down gives a proper coloring with `K` colors when `K > 0`.

The second part gives both orientations of each edge, with the labels of its ends and an integer
strictly between them. This lets the verifier use only order and equality tests on the binary
fields. It compares every two rows: a starting vertex must have the same label at every
occurrence, and rows starting together must give distinct neighbors different labels. Both
orientations are required for each listed edge, so each of its ends occurs as a starting vertex.
Extra rows do not affect soundness. Isolated vertices need no rows, even when the binary vertex
count is exponentially larger than the input length.

For an input of length `N`, the witness constructed from a labeling uses two rows per edge.
All five numbers in each row have at most `N + 1` bits, giving a quadratic bound including
the auxiliary coloring certificate and all delimiters.
-/

namespace MetaMathlibExt.Complexity.NPComplete.L21Labeling

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)
open GraphColoring.Verification (gcCheck graphColoringDec_iff witnessBound eval_witnessBound)

/-! ### The certificate on decoded data -/

-- A row `((u, v), (a, b), m)` describes the directed edge from `u` to `v`.
private abbrev Row := (ℕ × ℕ) × (ℕ × ℕ) × ℕ

private def fits (K : ℕ) (r : Row) : Bool :=
  let (a, b) := r.2.1
  let m := r.2.2
  !decide (K < a) &&
    ((decide (a < m) && decide (m < b)) || (decide (b < m) && decide (m < a)))

private def compatible (r s : Row) : Bool :=
  (!decide (r.1.1 = s.1.1) || (decide (r.2.1.1 = s.2.1.1) &&
    (decide (r.1.2 = s.1.2) || !decide (r.2.1.2 = s.2.1.2)))) &&
  (!decide (r.1.2 = s.1.1) || decide (r.2.1.2 = s.2.1.1))

private def covers (e : ℕ × ℕ) (rs : List Row) : Bool :=
  (rs.any fun r => decide (e = r.1)) && (rs.any fun r => decide (e.swap = r.1))

private def checkRows (i : L21LabelingInstance) (rs : List Row) : Bool :=
  (i.2.1.all fun e => covers e rs) && rs.all (fits i.2.2) &&
    rs.all fun r => rs.all (compatible r)

private theorem compatible_iff (r s : Row) : compatible r s = true ↔
    (r.1.1 = s.1.1 → r.2.1.1 = s.2.1.1 ∧ (r.1.2 = s.1.2 ∨ r.2.1.2 ≠ s.2.1.2)) ∧
    (r.1.2 = s.1.1 → r.2.1.2 = s.2.1.1) := by
  simp only [compatible, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, imp_iff_not_or, ne_eq]

private theorem fits_iff (K : ℕ) (r : Row) : fits K r = true ↔
    r.2.1.1 ≤ K ∧ ((r.2.1.1 < r.2.2 ∧ r.2.2 < r.2.1.2) ∨
      (r.2.1.2 < r.2.2 ∧ r.2.2 < r.2.1.1)) := by
  simp only [fits, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, not_lt]

private theorem dist_two {i : L21LabelingInstance} {x y : Fin i.1} :
    (Graph i).dist x y = 2 ↔ x ≠ y ∧ ¬(Graph i).Adj x y ∧
      ((Graph i).commonNeighbors x y).Nonempty := by
  rw [SimpleGraph.dist, ENat.toNat_eq_iff (by decide), Nat.cast_ofNat,
    SimpleGraph.edist_eq_two_iff]

private theorem feasible_of_rows {i : L21LabelingInstance} {rs : List Row}
    (h : checkRows i rs = true) : L21LabelingFeasible i := by
  simp only [checkRows, Bool.and_eq_true, List.all_eq_true, covers, List.any_eq_true,
    decide_eq_true_eq, fits_iff, compatible_iff] at h
  obtain ⟨⟨hc, hb⟩, hp⟩ := h
  have row {x y : Fin i.1} (ha : (Graph i).Adj x y) :
      ∃ r ∈ rs, (x.val, y.val) = r.1 := by
    rcases ha.2 with he | he
    · exact (hc (x.val, y.val) he).1
    · exact (hc (y.val, x.val) he).2
  -- A vertex not starting any row gets label zero.
  have assign (x : Fin i.1) : ∃ a ≤ i.2.2, ∀ r ∈ rs, r.1.1 = x.val → r.2.1.1 = a := by
    by_cases hv : ∃ s ∈ rs, s.1.1 = x.val
    · obtain ⟨s, hs, hsx⟩ := hv
      exact ⟨s.2.1.1, (hb s hs).1, fun r hr hrx =>
        ((hp r hr s hs).1 (hrx.trans hsx.symm)).1⟩
    · exact ⟨0, Nat.zero_le _, fun r hr hrx => (hv ⟨r, hr, hrx⟩).elim⟩
  choose f hf hlabel using assign
  have labeled {x y : Fin i.1} (ha : (Graph i).Adj x y) :
      ∃ r ∈ rs, r.1 = (x.val, y.val) ∧ r.2.1 = (f x, f y) := by
    obtain ⟨r, hr, he⟩ := row ha
    obtain ⟨s, hs, he'⟩ := row ha.symm
    refine ⟨r, hr, he.symm, Prod.ext (hlabel x r hr (congrArg Prod.fst he.symm)) ?_⟩
    exact ((hp r hr s hs).2 (by rw [← he, ← he'])).trans
      (hlabel y s hs (congrArg Prod.fst he'.symm))
  refine ⟨f, hf, ?_, ?_⟩
  · intro x y ha
    obtain ⟨r, hr, -, hr'⟩ := labeled ha
    have hm := (hb r hr).2
    rw [hr'] at hm
    dsimp only at hm
    rw [le_abs]
    omega
  · intro x y hd
    obtain ⟨hne, -, z, hz⟩ := dist_two.mp hd
    obtain ⟨hx, hy⟩ := (Graph i).mem_commonNeighbors.mp hz
    obtain ⟨r, hr, he, hl⟩ := labeled hx.symm
    obtain ⟨s, hs, he', hl'⟩ := labeled hy.symm
    have hxy := ((hp r hr s hs).1 (by rw [he, he'])).2
    rw [he, he', hl, hl'] at hxy
    have hn : f x ≠ f y := hxy.resolve_left (fun e => hne (Fin.ext e))
    rw [le_abs]
    omega

private theorem coloring_of_labels {i : L21LabelingInstance} (hk : 0 < i.2.2)
    (hf : L21LabelingFeasible i) : GraphColoring.GraphColoringFeasible i := by
  obtain ⟨f, hb, ha, -⟩ := hf
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨f v / 2, by have := hb v; omega⟩) ?_⟩
  intro x y h e
  have he : f x / 2 = f y / 2 := congrArg Fin.val e
  have := le_abs.mp (ha x y h)
  omega

private def boundedRow (i : L21LabelingInstance) (r : Row) : Prop :=
  r.1.1 < i.1 ∧ r.1.2 < i.1 ∧ r.2.1.1 ≤ i.2.2 ∧ r.2.1.2 ≤ i.2.2 ∧ r.2.2 ≤ i.2.2

private theorem rows_of_feasible {i : L21LabelingInstance} (hw : WellFormed i)
    (hf : L21LabelingFeasible i) : ∃ rs : List Row, checkRows i rs = true ∧
      rs.length = 2 * i.2.1.length ∧ ∀ r ∈ rs, boundedRow i r := by
  obtain ⟨f, hb, ha, hd⟩ := hf
  let label (v : ℕ) := if h : v < i.1 then f ⟨v, h⟩ else 0
  let make (e : ℕ × ℕ) : Row := (e, (label e.1, label e.2), min (label e.1) (label e.2) + 1)
  let rs := (i.2.1 ++ i.2.1.map Prod.swap).map make
  have spec (r : Row) (hr : r ∈ rs) : ∃ x y : Fin i.1, (Graph i).Adj x y ∧
      r = ((x.val, y.val), (f x, f y), min (f x) (f y) + 1) := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    have he' : e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e ∈ i.2.1 ∨ e.swap ∈ i.2.1) := by
      rcases List.mem_append.mp he with h | h
      · obtain ⟨hu, hv, hne, -⟩ := hw.2.1.2 e h
        exact ⟨hu, hv, hne, Or.inl h⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
        obtain ⟨hu, hv, hne, -⟩ := hw.2.1.2 p hp
        exact ⟨hv, hu, hne.symm, Or.inr hp⟩
    obtain ⟨hu, hv, hne, hmem⟩ := he'
    refine ⟨⟨e.1, hu⟩, ⟨e.2, hv⟩, ⟨fun eq => hne (congrArg Fin.val eq), hmem⟩, ?_⟩
    simp only [make, label, hu, hv, ↓reduceDIte]
  refine ⟨rs, ?_, by simp [rs, two_mul], ?_⟩
  · simp only [checkRows, Bool.and_eq_true, List.all_eq_true, covers, List.any_eq_true,
      decide_eq_true_eq, fits_iff, compatible_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e he
      exact ⟨⟨make e, List.mem_map_of_mem (List.mem_append_left _ he), rfl⟩,
        ⟨make e.swap, List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem he)), rfl⟩⟩
    · intro r hr
      obtain ⟨x, y, h, rfl⟩ := spec r hr
      have := le_abs.mp (ha x y h)
      exact ⟨hb x, by dsimp only; omega⟩
    · intro r hr s hs
      obtain ⟨x, y, hxy, rfl⟩ := spec r hr
      obtain ⟨u, v, huv, rfl⟩ := spec s hs
      dsimp only
      refine ⟨fun h => ?_, fun h => congrArg f (Fin.ext h)⟩
      obtain rfl := Fin.ext h
      refine ⟨rfl, ?_⟩
      by_cases e : y = v
      · exact Or.inl (congrArg Fin.val e)
      right
      by_cases hadj : (Graph i).Adj y v
      · have := le_abs.mp (ha y v hadj)
        omega
      · have h2 := dist_two.mpr ⟨e, hadj, x, (Graph i).mem_commonNeighbors.mpr
          ⟨hxy.symm, huv.symm⟩⟩
        have := le_abs.mp (hd y v h2)
        omega
  · intro r hr
    obtain ⟨x, y, h, rfl⟩ := spec r hr
    have := le_abs.mp (ha x y h)
    have hx := hb x
    have hy := hb y
    exact ⟨x.isLt, y.isLt, hx, hy, by dsimp only; omega⟩

/-! ### Reading the certificate on bit strings -/

private def readPair (p : List Bool) : ℕ × ℕ :=
  (decodeNat (firstFrame p), decodeNat (afterFrame p))

private def readRow (p : List Bool) : Row :=
  (readPair (firstFrame p), readPair (firstFrame (afterFrame p)),
    decodeNat (afterFrame (afterFrame p)))

private theorem readPair_eq {p : List Bool} {e : ℕ × ℕ} (h : bitDecode p = some e) :
    readPair p = e := by
  obtain ⟨hu, hv⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj hu) (Option.some.inj hv)

private theorem readRow_eq {p : List Bool} {r : Row} (h : bitDecode p = some r) :
    readRow p = r := by
  obtain ⟨he, hr⟩ := decode_pair_fields h
  obtain ⟨hl, hm⟩ := decode_pair_fields hr
  exact Prod.ext (readPair_eq he) (Prod.ext (readPair_eq hl) (Option.some.inj hm))

private def forward (e p : List Bool) : Bool :=
  decide ((readPair e).1 = (readRow p).1.1) && decide ((readPair e).2 = (readRow p).1.2)

private def backward (e p : List Bool) : Bool :=
  decide ((readPair e).2 = (readRow p).1.1) && decide ((readPair e).1 = (readRow p).1.2)

private def rawCover (w e : List Bool) : Bool := anyF forward e w && anyF backward e w

private def rawFits (k p : List Bool) : Bool := fits (decodeNat k) (readRow p)

private def rawPair (p q : List Bool) : Bool := compatible (readRow p) (readRow q)

private def rawAgainst (w p : List Bool) : Bool := allF rawPair p w

private def rawRows (x w : List Bool) : Bool :=
  allF rawCover w (firstFrame (afterFrame x)) && allF rawFits (afterFrame (afterFrame x)) w &&
    allF rawAgainst w w

private theorem rawCover_eq {w e : List Bool} {rs : List Row} {uv : ℕ × ℕ}
    (hw : bitDecode w = some rs) (he : bitDecode e = some uv) : rawCover w e = covers uv rs := by
  unfold rawCover covers
  congr 1
  · apply anyF_decode hw
    intro p r hr
    simp only [forward, readRow_eq hr, readPair_eq he, Prod.ext_iff, Bool.decide_and]
  · apply anyF_decode hw
    intro p r hr
    simp only [backward, readRow_eq hr, readPair_eq he, Prod.ext_iff, Bool.decide_and,
      Prod.fst_swap, Prod.snd_swap]

private theorem rawRows_eq {x w : List Bool} {i : L21LabelingInstance} {rs : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rs) : rawRows x w = checkRows i rs := by
  obtain ⟨-, ht⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields ht
  have ek : decodeNat (afterFrame (afterFrame x)) = i.2.2 := Option.some.inj hk
  unfold rawRows checkRows
  congr 1
  · congr 1
    · exact allF_decode he fun _ _ hp => rawCover_eq hw hp
    · apply allF_decode hw
      intro p r hr
      rw [rawFits, ek, readRow_eq hr]
  · apply allF_decode hw
    intro p r hr
    unfold rawAgainst
    apply allF_decode hw
    intro q s hs
    rw [rawPair, readRow_eq hr, readRow_eq hs]

private def positiveFields (x : List Bool) : Bool :=
  !(firstFrame x).isEmpty && !(afterFrame (afterFrame x)).isEmpty

private theorem positiveFields_iff {x : List Bool} {i : L21LabelingInstance}
    (hx : bitDecode x = some i) : positiveFields x = true ↔ 0 < i.1 ∧ 0 < i.2.2 := by
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  obtain ⟨-, hk⟩ := decode_pair_fields ht
  have en : decodeNat (firstFrame x) = i.1 := Option.some.inj hn
  have ek : decodeNat (afterFrame (afterFrame x)) = i.2.2 := Option.some.inj hk
  rw [← en, ← ek]
  simp [positiveFields, Nat.pos_iff_ne_zero, decodeNat_eq_zero_iff]

private def verify (q : List Bool × List Bool) : Bool :=
  gcCheck q.1 (firstFrame q.2) && positiveFields q.1 &&
    (bitDecode (α := List Row) (afterFrame q.2)).isSome && rawRows q.1 (afterFrame q.2)

/-! ### Polynomial time by loops over frames -/

private theorem polyRawCover : IsPolyTime fun s => rawCover (firstFrame s) (afterFrame s) := by
  have u := polyFirstFrame.comp polyFirstFrame
  have v := polyFirstFrame.comp polyAfterFrame
  have e := polyAfterFrame.comp polyFirstFrame
  have h₁ : IsPolyTime fun s => forward (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq u (e.comp polyFirstFrame)) (polyNatEq v (e.comp polyAfterFrame))
  have h₂ : IsPolyTime fun s => backward (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq v (e.comp polyFirstFrame)) (polyNatEq u (e.comp polyAfterFrame))
  exact combine Bool.and (polyAnyF h₁ polyAfterFrame polyFirstFrame)
    (polyAnyF h₂ polyAfterFrame polyFirstFrame)

private theorem polyRawFits : IsPolyTime fun s => rawFits (firstFrame s) (afterFrame s) := by
  have t := polyAfterFrame.comp polyAfterFrame
  have l := t.comp polyFirstFrame
  have a := l.comp polyFirstFrame
  have b := l.comp polyAfterFrame
  have m := t.comp polyAfterFrame
  exact combine Bool.and (polyNotB (polyNatLt polyFirstFrame a)) (combine Bool.or
    (combine Bool.and (polyNatLt a m) (polyNatLt m b))
    (combine Bool.and (polyNatLt b m) (polyNatLt m a)))

private theorem polyRawPair : IsPolyTime fun s => rawPair (firstFrame s) (afterFrame s) := by
  have e := polyFirstFrame.comp polyFirstFrame
  have e' := polyAfterFrame.comp polyFirstFrame
  have l := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
  have l' := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have uu := polyNatEq (e.comp polyFirstFrame) (e'.comp polyFirstFrame)
  have vv := polyNatEq (e.comp polyAfterFrame) (e'.comp polyAfterFrame)
  have vu := polyNatEq (e.comp polyAfterFrame) (e'.comp polyFirstFrame)
  have aa := polyNatEq (l.comp polyFirstFrame) (l'.comp polyFirstFrame)
  have bb := polyNatEq (l.comp polyAfterFrame) (l'.comp polyAfterFrame)
  have ba := polyNatEq (l.comp polyAfterFrame) (l'.comp polyFirstFrame)
  exact combine Bool.and
    (combine Bool.or (polyNotB uu) (combine Bool.and aa (combine Bool.or vv (polyNotB bb))))
    (combine Bool.or (polyNotB vu) ba)

private theorem polyVerify : IsPolyTime verify := by
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have rs := w.comp polyAfterFrame
  have k := (x.comp polyAfterFrame).comp polyAfterFrame
  have gc := (StreamScan.polyPair x (w.comp polyFirstFrame)).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have pos := combine Bool.and (polyNotB ((x.comp polyFirstFrame).comp polyIsEmpty))
    (polyNotB (k.comp polyIsEmpty))
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have rows : PolyDecodable (List Row) :=
    polyDecodable_list (polyDecodable_prod pair (polyDecodable_prod pair polyDecodable_nat))
  have against : IsPolyTime fun s => rawAgainst (firstFrame s) (afterFrame s) :=
    polyAllF polyRawPair polyAfterFrame polyFirstFrame
  have check := combine Bool.and (combine Bool.and
    (polyAllF polyRawCover rs ((x.comp polyAfterFrame).comp polyFirstFrame))
    (polyAllF polyRawFits k rs)) (polyAllF against rs rs)
  have total := combine Bool.and (combine Bool.and (combine Bool.and gc pos) (rows _ rs)) check
  refine polyFromRaw total fun ⟨a, b⟩ => ?_
  rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode]
  rfl

/-! ### Size of the certificate -/

private theorem rows_length {i : L21LabelingInstance} {M : ℕ}
    (hn : i.1.size ≤ M) (hk : i.2.2.size ≤ M) (rs : List Row)
    (hb : ∀ r ∈ rs, boundedRow i r) : (bitEncode rs).length ≤ rs.length * (26 * M + 13) := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    obtain ⟨hu, hv, ha, hb', hm⟩ := hb r List.mem_cons_self
    have u := (Nat.size_le_size hu.le).trans hn
    have v := (Nat.size_le_size hv.le).trans hn
    have a := (Nat.size_le_size ha).trans hk
    have b := (Nat.size_le_size hb').trans hk
    have m := (Nat.size_le_size hm).trans hk
    have ht := ih fun s hs => hb s (List.mem_cons_of_mem _ hs)
    have er : bitEncode r = delimit (bitEncode r.1) ++
        (delimit (bitEncode r.2.1) ++ bitEncode r.2.2) := rfl
    change (delimit (bitEncode r) ++ bitEncode rs).length ≤ _
    simp only [er, List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      BinaryNatEncoding.length_bitEncode, List.length_cons]
    rw [Nat.succ_mul rs.length]
    omega

private theorem certificate_length {i : L21LabelingInstance} {x c : List Bool}
    (hx : bitDecode x = some i) (hc : c.length ≤ witnessBound.eval x.length) {rs : List Row}
    (hl : rs.length = 2 * i.2.1.length) (hb : ∀ r ∈ rs, boundedRow i r) :
    (delimit c ++ bitEncode rs).length ≤
      (Polynomial.C 100 * (Polynomial.X + 1) ^ 2).eval x.length := by
  have size (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
    rw [← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  obtain ⟨-, hk⟩ := decode_pair_fields ht
  have en : decodeNat (firstFrame x) = i.1 := Option.some.inj hn
  have ek : decodeNat (afterFrame (afterFrame x)) = i.2.2 := Option.some.inj hk
  have sn : i.1.size ≤ x.length + 1 := by
    rw [← en]
    have := length_frames x
    exact (size _).trans (by omega)
  have sk : i.2.2.size ≤ x.length + 1 := by
    rw [← ek]
    exact (size _).trans (Nat.add_le_add_right
      ((length_afterFrame_le _).trans (length_afterFrame_le x)) 1)
  have hE : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hr := (rows_length sn sk rs hb).trans (Nat.mul_le_mul_right _
    (show rs.length ≤ 2 * x.length by omega))
  rw [eval_witnessBound] at hc
  simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  nlinarith

/-- **L(2,1)-LABELING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem l21Labeling_mem_NP :
    l21LabelingDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := L21LabelingInstance) x with
  | none => simp [l21LabelingDec, verify, gcCheck, hx]
  | some i =>
    simp only [l21LabelingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      have hgc : GraphColoring.graphColoringDec x = true := by
        simp only [GraphColoring.graphColoringDec, hx, decide_eq_true_eq]
        exact ⟨hw.2.1, coloring_of_labels hw.2.2 hf⟩
      obtain ⟨c, hc, hpass⟩ := (graphColoringDec_iff x).mp hgc
      obtain ⟨rs, hr, hl, hb⟩ := rows_of_feasible hw hf
      refine ⟨delimit c ++ bitEncode rs, certificate_length hx hc hl hb, ?_⟩
      have pos := (positiveFields_iff hx).mpr ⟨hw.1, hw.2.2⟩
      simp only [verify, firstFrame_delimit, afterFrame_delimit, hpass, pos, bitDecode_bitEncode,
        Option.isSome_some, rawRows_eq hx (bitDecode_bitEncode rs), hr, Bool.true_and]
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true, positiveFields_iff hx, Option.isSome_iff_exists] at hv
      obtain ⟨⟨⟨hc, hn, hk⟩, rs, hdec⟩, hr⟩ := hv
      rw [rawRows_eq hx hdec] at hr
      refine ⟨⟨hn, ?_, hk⟩, feasible_of_rows hr⟩
      cases hd : bitDecode (α := List (ℕ × ℕ)) (firstFrame w) with
      | none => simp [gcCheck, hx, hd] at hc
      | some cs =>
        have ho : GraphColoring.Verification.ok i.1 i.2.2 i.2.1 cs = true := by
          simpa only [gcCheck, hx, hd] using hc
        exact (GraphColoring.Verification.sound ho).1

end MetaMathlibExt.Complexity.NPComplete.L21Labeling
