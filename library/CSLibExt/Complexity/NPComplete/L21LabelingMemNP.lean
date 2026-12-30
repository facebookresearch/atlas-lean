/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.L21LabelingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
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
open Cslib.Complexity.PolyTimeKit Cslib.Complexity.FramedCNF
open GraphColoring.Verification (gcCheck ok witness_length_le)
open DecodedInputTests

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

-- Bit-string examples run the decoded predicates directly.
private def rawRows (x w : List Bool) : Bool :=
  match bitDecode (α := L21LabelingInstance) x, bitDecode (α := List Row) w with
  | some i, some rs => checkRows i rs
  | _, _ => false

private theorem rawRows_eq {x w : List Bool} {i : L21LabelingInstance} {rs : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rs) : rawRows x w = checkRows i rs := by
  simp [rawRows, hx, hw]

private def positiveFields (x : List Bool) : Bool :=
  match bitDecode (α := L21LabelingInstance) x with
  | some i => decide (0 < i.1 ∧ 0 < i.2.2)
  | none => false

private theorem positiveFields_iff {x : List Bool} {i : L21LabelingInstance}
    (hx : bitDecode x = some i) : positiveFields x = true ↔ 0 < i.1 ∧ 0 < i.2.2 := by
  simp [positiveFields, hx]

private def verify (q : List Bool × List Bool) : Bool :=
  gcCheck q.1 (firstFrame q.2) && positiveFields q.1 &&
    (bitDecode (α := List Row) (afterFrame q.2)).isSome && rawRows q.1 (afterFrame q.2)

private abbrev Cert := List (ℕ × ℕ) × List Row

private def check (i : L21LabelingInstance) (c : Cert) : Prop :=
  ok i.1 i.2.2 i.2.1 c.1 = true ∧ (0 < i.1 ∧ 0 < i.2.2) ∧ checkRows i c.2 = true

private theorem checkPoly : Checks (fun z : L21LabelingInstance × Cert => check z.1 z.2) := by
  have h := Reads.self (α := L21LabelingInstance × Cert)
  have rs := h.snd.snd
  have k := h.fst.snd.snd
  unfold check
  apply Checks.and
  · -- Use the given span as the color bound, rather than the number of vertices.
    refine ⟨_, (StreamScan.polyPair polyFirstFrame (polyAfterFrame.comp polyFirstFrame)).comp
      GraphColoring.Verification.isPolyTime_gcCheck, ?_⟩
    intro s z hz
    obtain ⟨hi, hc⟩ := decode_pair_fields hz
    simp only [Function.comp_apply, gcCheck, hi, (decode_pair_fields hc).1]
  apply Checks.and ((Checks.lt (.const 0) h.fst.fst).and (Checks.lt (.const 0) k))
  simp only [checkRows, Bool.and_eq_true, List.all_eq_true, covers, List.any_eq_true,
    decide_eq_true_eq, fits_iff, compatible_iff, Prod.ext_iff, Prod.fst_swap, Prod.snd_swap,
    ne_eq, ← not_lt]
  apply Checks.and
  · apply Checks.and
    · apply Checks.all h.fst.snd.fst
      apply Checks.and
      · apply Checks.any rs.lift
        exact (Checks.eq Reads.self.fst.snd.fst Reads.self.snd.fst.fst).and
          (Checks.eq Reads.self.fst.snd.snd Reads.self.snd.fst.snd)
      · apply Checks.any rs.lift
        exact (Checks.eq Reads.self.fst.snd.snd Reads.self.snd.fst.fst).and
          (Checks.eq Reads.self.fst.snd.fst Reads.self.snd.fst.snd)
    · apply Checks.all rs
      have r := (Reads.self (α := (L21LabelingInstance × Cert) × Row)).snd
      have a := r.snd.fst.fst
      have b := r.snd.fst.snd
      have m := r.snd.snd
      exact (Checks.lt k.lift a).not.and (((Checks.lt a m).and (Checks.lt m b)).or
        ((Checks.lt b m).and (Checks.lt m a)))
  · apply Checks.all rs
    apply Checks.all rs.lift
    have t := Reads.self (α := ((L21LabelingInstance × Cert) × Row) × Row)
    have r := t.fst.snd
    have s := t.snd
    exact ((Checks.eq r.fst.fst s.fst.fst).imp ((Checks.eq r.snd.fst.fst s.snd.fst.fst).and
      ((Checks.eq r.fst.snd s.fst.snd).or (Checks.eq r.snd.fst.snd s.snd.fst.snd).not))).and
      ((Checks.eq r.fst.snd s.fst.fst).imp (Checks.eq r.snd.fst.snd s.snd.fst.fst))

/-- **L(2,1)-LABELING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem l21Labeling_mem_NP :
    l21LabelingDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have pair := polyDecodable_prod hn hn
  have edges := polyDecodable_list pair
  have inst := polyDecodable_prod hn (polyDecodable_prod edges hn)
  have rows := polyDecodable_list (polyDecodable_prod pair (polyDecodable_prod pair hn))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ L21LabelingFeasible i)
    inst (polyDecodable_prod edges rows) (Polynomial.C 100 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) checkPoly (fun i c h => ?_) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := L21LabelingInstance) x <;> simp [l21LabelingDec, hx]
  · obtain ⟨hc, ⟨hn, hk⟩, hr⟩ := h
    exact ⟨⟨hn, (GraphColoring.Verification.sound hc).1, hk⟩, feasible_of_rows hr⟩
  · obtain ⟨hw, hf⟩ := hg
    obtain ⟨cs, hc, hcs, hbcs⟩ := GraphColoring.Verification.complete (n := i.1)
      (es := i.2.1) (K := i.2.2) hw.2.1 (coloring_of_labels hw.2.2 hf)
    obtain ⟨rs, hr, hl, hb⟩ := rows_of_feasible hw hf
    refine ⟨(cs, rs), ⟨hc, ⟨hw.1, hw.2.2⟩, hr⟩, ?_⟩
    have hE := decoded_middle_list_length_le hx
    have colors := witness_length_le cs (2 * i.2.1.length) hbcs
    obtain ⟨u, rest, rfl, hu, ht⟩ := decoded_pair_parts hx
    obtain ⟨e, k, rfl, _, hk⟩ := decoded_pair_parts ht
    have su := length_normalizeNat_le u
    have sk := length_normalizeNat_le k
    simp only [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat,
      Option.some.inj hu, Option.some.inj hk] at su sk
    let N := (delimit u ++ (delimit e ++ k)).length
    have hrow : ∀ r ∈ rs, (bitEncode r).length ≤ 13 * (N + 1) + 6 := by
      intro r h
      obtain ⟨hu, hv, ha, hb, hm⟩ := hb r h
      have := (Nat.size_le_size hu.le).trans su
      have := (Nat.size_le_size hv.le).trans su
      have := (Nat.size_le_size ha).trans sk
      have := (Nat.size_le_size hb).trans sk
      have := (Nat.size_le_size hm).trans sk
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode, N,
        List.length_append, length_delimit]
      omega
    have hrows := length_bitEncode_list_le hrow
    rw [hl] at hrows
    rw [hcs] at colors
    rw [length_bitEncode_prod]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    change i.2.1.length ≤ N at hE
    nlinarith

end MetaMathlibExt.Complexity.NPComplete.L21Labeling
