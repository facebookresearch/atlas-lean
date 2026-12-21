/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.Complexity
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.OfFn

/-!
# CIRCULAR ONES SUBMATRIX belongs to NP

For a nonempty matrix the certificate lists pairs `(rank, column)` in strictly increasing rank
order. Ranks let the verifier check consecutiveness by looping over triples of records. Comparing
every pair of records checks that equal columns have equal ranks. All loops run over framed
lists, not over the values of binary integers. In particular, when there are no rows, the width
need not be bounded by the input length: compare `K` with `n` directly and use no records.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SR14] CONSECUTIVE ONES SUBMATRIX, p. 229
(comment: the variant in which `B` must have the "circular ones" property, i.e., the columns of
`B` can be permuted so that in each row either all the `1`'s or all the `0`'s occur
consecutively, is also NP-complete; main-entry reference [Booth, 1975]);
K. S. Booth, *PQ-Tree Algorithms*, Ph.D. thesis, University of California, Berkeley (1975), as
cited by Garey and Johnson (the thesis itself was not available).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CircularOnesSubmatrix

-- Expand the shared input abbreviation here: the block minimization module is in WantedExt.
local notation "MatrixInput" => ℕ × List (List Bool) × ℕ

/-- In the column order `f`, the entries of `row` equal to `b` occur consecutively: if the
entries in columns `f j₁` and `f j₃` are `b` and `j₁ ≤ j₂ ≤ j₃`, then the entry in column
`f j₂` is `b`. -/
def EntriesConsecutive {K n : ℕ} (row : List Bool) (f : Fin K → Fin n) (b : Bool) : Prop :=
  ∀ j₁ j₂ j₃ : Fin K, j₁ ≤ j₂ → j₂ ≤ j₃ →
    row.getD (f j₁) false = b → row.getD (f j₃) false = b → row.getD (f j₂) false = b

/-- Some `K` distinct columns of `A`, in some order `f`, form a matrix in which, in every row,
the `1`'s occur consecutively or the `0`'s occur consecutively. -/
def CircularOnesSubmatrixFeasible (i : MatrixInput) : Prop :=
  ∃ f : Fin i.2.2 → Fin i.1, Function.Injective f ∧
    ∀ row ∈ i.2.1, EntriesConsecutive row f true ∨ EntriesConsecutive row f false

open Classical in
/-- CIRCULAR ONES SUBMATRIX as a decision problem over bitstrings. -/
noncomputable def circularOnesSubmatrixDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MatrixInput) x with
  | some i => decide (((∀ row ∈ i.2.1, row.length = i.1) ∧ 0 < i.2.2) ∧
      CircularOnesSubmatrixFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree
  (ascending ascending_iff length_encode_list_le)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### The ranked column certificate -/

private abbrev Record := ℕ × ℕ

private def consecutive (row : List Bool) (w : List Record) (b : Bool) : Bool :=
  w.all fun p => w.all fun q => w.all fun r =>
    decide (q.1 < p.1) || decide (r.1 < q.1) || !(row.getD p.2 false == b) ||
      !(row.getD r.2 false == b) || (row.getD q.2 false == b)

private theorem consecutive_iff {row : List Bool} {w : List Record} {b : Bool} :
    consecutive row w b = true ↔ ∀ p ∈ w, ∀ q ∈ w, ∀ r ∈ w, p.1 ≤ q.1 → q.1 ≤ r.1 →
      row.getD p.2 false = b → row.getD r.2 false = b → row.getD q.2 false = b := by
  simp [consecutive, imp_iff_not_or, or_assoc]

private def check (i : MatrixInput) (w : List Record) : Bool :=
  decide (0 < i.2.2) && !decide (i.1 < i.2.2) &&
    i.2.1.all (fun row => decide (row.length = i.1)) &&
    (decide (i.2.1.length = 0) || (decide (w.length = i.2.2) &&
      ascending Prod.fst w (i.2.2, 0) &&
      w.all (fun p => decide (p.2 < i.1) && w.all fun q =>
        !decide (p.2 = q.2) || decide (p.1 = q.1)) &&
      i.2.1.all fun row => consecutive row w true || consecutive row w false))

private theorem sound {i : MatrixInput} {w : List Record}
    (h : check i w = true) :
    ((∀ row ∈ i.2.1, row.length = i.1) ∧ 0 < i.2.2) ∧ CircularOnesSubmatrixFeasible i := by
  obtain ⟨n, rows, k⟩ := i
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.all_eq_true, List.length_eq_zero_iff] at h
  obtain ⟨⟨⟨hk, hkn⟩, hrows⟩, hw⟩ := h
  refine ⟨⟨hrows, hk⟩, ?_⟩
  rcases hw with rfl | ⟨⟨⟨rfl, ha⟩, hc⟩, hr⟩
  · exact ⟨Fin.castLE hkn, Fin.castLE_injective hkn, by simp⟩
  have hmono : StrictMono (fun j : Fin w.length => (w.get j).1) :=
    List.pairwise_iff_get.mp (List.pairwise_map.mp (ascending_iff.mp ha).2.1)
  let f : Fin w.length → Fin n := fun j => ⟨(w.get j).2, (hc _ (w.get_mem j)).1⟩
  refine ⟨f, ?_, fun row hm => ?_⟩
  · intro a b hab
    exact hmono.injective (((hc _ (w.get_mem a)).2 _ (w.get_mem b)).resolve_left
      (not_not.mpr (congrArg Fin.val hab)))
  · have transfer {b : Bool} (hb : consecutive row w b = true) : EntriesConsecutive row f b := by
      intro u v z huv hvz
      exact consecutive_iff.mp hb _ (w.get_mem u) _ (w.get_mem v) _ (w.get_mem z)
        (hmono.monotone huv) (hmono.monotone hvz)
    exact (hr row hm).imp transfer transfer

private def records {k n : ℕ} (f : Fin k → Fin n) : List Record :=
  List.ofFn fun j => (j.val, (f j).val)

private theorem complete {n k : ℕ} {rows : List (List Bool)}
    (hw : (∀ row ∈ rows, row.length = n) ∧ 0 < k)
    {f : Fin k → Fin n} (hi : Function.Injective f)
    (hr : ∀ row ∈ rows, EntriesConsecutive row f true ∨ EntriesConsecutive row f false) :
    check (n, rows, k) (if rows = [] then [] else records f) = true := by
  have hkn : k ≤ n := by simpa using Fintype.card_le_of_injective f hi
  obtain ⟨hrows, hk⟩ := hw
  change 0 < k at hk
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.all_eq_true, List.length_eq_zero_iff]
  refine ⟨⟨⟨hk, hkn⟩, hrows⟩, ?_⟩
  by_cases hn : rows = []
  · exact Or.inl hn
  simp only [hn, ↓reduceIte]
  refine Or.inr ⟨⟨⟨List.length_ofFn, ascending_iff.mpr ?_⟩, ?_⟩, ?_⟩
  · refine ⟨mt List.ofFn_eq_nil_iff.mp hk.ne', List.pairwise_map.mpr ?_, ?_⟩
    · exact List.pairwise_ofFn.mpr fun _ _ h => h
    · intro p hp
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
      exact j.isLt
  · intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    refine ⟨(f j).isLt, fun q hq => or_iff_not_imp_left.mpr ?_⟩
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hq
    exact fun h => congrArg Fin.val (hi (Fin.ext (not_not.mp h)))
  · intro row hm
    have transfer {b : Bool} (hb : EntriesConsecutive row f b) :
        consecutive row (records f) b = true := by
      refine consecutive_iff.mpr fun p hp q hq r hr => ?_
      obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hp
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hq
      obtain ⟨z, rfl⟩ := List.mem_ofFn.mp hr
      exact hb u v z
    exact (hr row hm).imp transfer transfer

private theorem certificate_bound {x : List Bool} {n k : ℕ} {rows : List (List Bool)}
    (hx : bitDecode x = some (n, rows, k)) (hw : (∀ row ∈ rows, row.length = n) ∧ 0 < k)
    {f : Fin k → Fin n} (hi : Function.Injective f) :
    (bitEncode (if rows = [] then [] else records f)).length ≤ x.length * (6 * x.length + 3) := by
  split
  · exact Nat.zero_le _
  rename_i hne
  obtain ⟨row, hm⟩ := List.exists_mem_of_ne_nil rows hne
  obtain ⟨_, t, rfl, _, ht⟩ := decoded_pair_parts hx
  obtain ⟨y, _, rfl, hy, _⟩ := decoded_pair_parts ht
  have hylen := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hy
  have hn : n ≤ y.length := (hw.1 row hm).symm.le.trans
    ((List.le_sum_of_mem (List.mem_map_of_mem hm)).trans hylen)
  have hk : k ≤ n := by simpa using Fintype.card_le_of_injective f hi
  have hb : ∀ p ∈ records f, (bitEncode p).length ≤ 3 * n + 1 := by
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    have hj := Nat.size_le.mpr ((j.isLt.trans_le hk).trans Nat.lt_two_pow_self)
    have hf := Nat.size_le.mpr ((f j).isLt.trans Nat.lt_two_pow_self)
    change (delimit (bitEncode j.val) ++ bitEncode (f j).val).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  apply (length_encode_list_le _ hb).trans
  simp only [records, List.length_ofFn, List.length_append, length_delimit]
  exact Nat.mul_le_mul (by omega) (by omega)

/-! ### Checks on the framed input and certificate -/

private abbrev Bits := List Bool

private def rank (p : Bits) : ℕ := decodeNat (firstFrame p)

private def readsBit (b : Bool) (row p : Bits) : Bool :=
  (frameAt (afterFrame p) row).headD false == b

-- The context for the innermost loop is the second record, then the first record, then the row.
private def triple (b : Bool) (c r : Bits) : Bool :=
  let q := firstFrame c
  let p := firstFrame (afterFrame c)
  let row := afterFrame (afterFrame c)
  decide (rank q < rank p) || decide (rank r < rank q) ||
    !readsBit b row p || !readsBit b row r || readsBit b row q

private def middle (b : Bool) (c q : Bits) : Bool :=
  allF (triple b) (delimit q ++ afterFrame c) (firstFrame c)

private def outer (b : Bool) (c p : Bits) : Bool :=
  allF (middle b) (delimit (firstFrame c) ++ (delimit p ++ afterFrame c)) (firstFrame c)

private def rowTest (w row : Bits) : Bool :=
  allF (outer true) (delimit w ++ row) w || allF (outer false) (delimit w ++ row) w

private def sameColumn (p q : Bits) : Bool :=
  !decide (decodeNat (afterFrame p) = decodeNat (afterFrame q)) ||
    decide (decodeNat (firstFrame p) = decodeNat (firstFrame q))

private def columnTest (c p : Bits) : Bool :=
  decide (decodeNat (afterFrame p) < decodeNat (firstFrame c)) && allF sameColumn p (afterFrame c)

private def raw (x w : Bits) : Bool :=
  let n := firstFrame x
  let rows := firstFrame (afterFrame x)
  let k := afterFrame (afterFrame x)
  decide (decodeNat [] < decodeNat k) && !decide (decodeNat n < decodeNat k) &&
    allF frameCountEq n rows &&
    (frameCountEq [] rows || (frameCountEq k w &&
      all2 (fun _ p q => decide (rank p < rank q)) [] w
        (afterFrame w ++ delimit (delimit k ++ [])) &&
      allF columnTest (delimit n ++ w) w && allF rowTest w rows))

private def verify (z : Bits × Bits) : Bool :=
  (bitDecode (α := MatrixInput) z.1).isSome &&
    (bitDecode (α := List Record) z.2).isSome && raw z.1 z.2

private theorem readsBit_eq {a p : Bits} {row : List Bool} {u : Record}
    (ha : bitDecode a = some row) (hp : bitDecode p = some u) (b : Bool) :
    readsBit b a p = (row.getD u.2 false == b) := by
  have he : decodeNat (afterFrame p) = u.2 := Option.some.inj (decode_pair_fields hp).2
  unfold readsBit
  rw [← he]
  by_cases h : decodeNat (afterFrame p) < row.length
  · rw [bool_eq_of_decode (frameAt_decode ha h), List.getD_eq_getElem _ _ h, List.headD_cons]
  · obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp ha
    have hl := length_eq_of_mapM_eq_some _ hm
    rw [List.getD_eq_default _ _ (not_lt.mp h), frameAt, hb]
    simp only [List.getD_eq_default _ _ (show bs.length ≤ decodeNat (afterFrame p) by omega),
      List.headD_nil]

private theorem outer_eq {a w : Bits} {row : List Bool} {l : List Record}
    (ha : bitDecode a = some row) (hw : bitDecode w = some l) (b : Bool) :
    allF (outer b) (delimit w ++ a) w = consecutive row l b := by
  unfold consecutive
  refine allF_decode hw fun p u hp => ?_
  simp only [outer, firstFrame_delimit, afterFrame_delimit]
  refine allF_decode hw fun q v hq => ?_
  simp only [middle, firstFrame_delimit, afterFrame_delimit]
  refine allF_decode hw fun r z hr => ?_
  simp only [triple, firstFrame_delimit, afterFrame_delimit, rank, readsBit_eq ha hp,
    readsBit_eq ha hq, readsBit_eq ha hr, Option.some.inj (decode_pair_fields hp).1,
    Option.some.inj (decode_pair_fields hq).1, Option.some.inj (decode_pair_fields hr).1]

private theorem raw_eq {x w : Bits} {i : MatrixInput} {l : List Record}
    (hx : bitDecode x = some i) (hw : bitDecode w = some l) : raw x w = check i l := by
  obtain ⟨n, rows, k⟩ := i
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  obtain ⟨ha, hk⟩ := decode_pair_fields ht
  have en : decodeNat (firstFrame x) = n := Option.some.inj hn
  have ek : decodeNat (afterFrame (afterFrame x)) = k := Option.some.inj hk
  have hzero : decodeNat [] = 0 := rfl
  have hs : bitDecode (α := Record) (delimit (afterFrame (afterFrame x)) ++ []) = some (k, 0) := by
    rw [← ek, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    rfl
  have hasc : all2 (fun _ p q => decide (rank p < rank q)) [] w
      (afterFrame w ++ delimit (delimit (afterFrame (afterFrame x)) ++ [])) =
      ascending Prod.fst l (k, 0) := by
    -- The final comparison is with a record of rank k, so the last real rank is also bounded.
    have hshift : bitDecode (α := List Record)
        (afterFrame w ++ delimit (delimit (afterFrame (afterFrame x)) ++ [])) =
        some (l.tail ++ [(k, 0)]) := by
      obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
      have htail : bs.tail.mapM (bitDecode (α := Record)) = some l.tail := by
        apply List.mapM_eq_some_iff_forall₂.mpr
        cases List.mapM_eq_some_iff_forall₂.mp hm with
        | nil => exact .nil
        | cons _ h => exact h
      let s := delimit (afterFrame (afterFrame x)) ++ []
      have he : afterFrame w ++ delimit s = ((bs.tail ++ [s]).map delimit).flatten := by
        rw [blocks_decode_sound hb]
        cases bs <;> simp
      change (undelimitBlocks (afterFrame w ++ delimit s)).bind (List.mapM bitDecode) = _
      rw [he, undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_append, htail,
        List.mapM_cons, hs]
      rfl
    refine all2_decode (Q := fun p q => decide (p.1 < q.1)) hw hshift fun p q u v hp hq => ?_
    simp only [rank, Option.some.inj (decode_pair_fields hp).1,
      Option.some.inj (decode_pair_fields hq).1]
  have hwidth : allF frameCountEq (firstFrame x) (firstFrame (afterFrame x)) =
      rows.all (fun row => decide (row.length = n)) := by
    refine allF_decode ha fun a row h => ?_
    rw [frameCountEq_decode h, en]
  have hcol : allF columnTest (delimit (firstFrame x) ++ w) w =
      l.all (fun p => decide (p.2 < n) && l.all fun q =>
        !decide (p.2 = q.2) || decide (p.1 = q.1)) := by
    refine allF_decode hw fun p u hp => ?_
    simp only [columnTest, firstFrame_delimit, afterFrame_delimit, en,
      Option.some.inj (decode_pair_fields hp).2]
    congr 1
    refine allF_decode hw fun q v hq => ?_
    rw [sameColumn, Option.some.inj (decode_pair_fields hp).1,
      Option.some.inj (decode_pair_fields hq).1, Option.some.inj (decode_pair_fields hp).2,
      Option.some.inj (decode_pair_fields hq).2]
  have hrow : allF rowTest w (firstFrame (afterFrame x)) =
      rows.all (fun row => consecutive row l true || consecutive row l false) := by
    refine allF_decode ha fun a row h => ?_
    rw [rowTest, outer_eq h hw, outer_eq h hw]
  simp only [raw, check, hzero, ek, en, hwidth, frameCountEq_decode ha, frameCountEq_decode hw,
    hasc, hcol, hrow]

/-! ### Polynomial running time and NP membership -/

private theorem polyReadsBit (b : Bool) {row p : Bits → Bits} (hr : IsPolyTime row)
    (hp : IsPolyTime p) : IsPolyTime fun s => readsBit b (row s) (p s) := by
  have h := polyHead (polyFrameAt (hp.comp polyAfterFrame) hr)
  exact combine (fun v _ => v == b) h h

private theorem polyOuter (b : Bool) :
    IsPolyTime fun s => outer b (firstFrame s) (afterFrame s) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hq := hf.comp hf
  have hp := (hf.comp ha).comp hf
  have hrow := (hf.comp ha).comp ha
  have htr : IsPolyTime fun s => triple b (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (combine Bool.or (combine Bool.or
      (polyNatLt (hq.comp hf) (hp.comp hf)) (polyNatLt (ha.comp hf) (hq.comp hf)))
      (polyNotB (polyReadsBit b hrow hp))) (polyNotB (polyReadsBit b hrow ha)))
      (polyReadsBit b hrow hq)
  have hm : IsPolyTime fun s => middle b (firstFrame s) (afterFrame s) :=
    polyAllF htr (polyPack ha (hf.comp ha)) (hf.comp hf)
  exact polyAllF hm (polyPack (hf.comp hf) (polyPack ha (hf.comp ha))) (hf.comp hf)

private theorem polyRaw {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => raw (x s) (w s) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hn := hx.comp hf
  have hrows := (hx.comp ha).comp hf
  have hk := (hx.comp ha).comp ha
  have hempty := polyConst []
  have hkey : IsPolyTime fun s => decide (rank (firstFrame (afterFrame s)) <
      rank (afterFrame (afterFrame s))) :=
    polyNatLt ((ha.comp hf).comp hf) ((ha.comp ha).comp hf)
  have hsame : IsPolyTime fun s => sameColumn (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq (hf.comp ha) (ha.comp ha)))
      (polyNatEq (hf.comp hf) (ha.comp hf))
  have hcol : IsPolyTime fun s => columnTest (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (ha.comp ha) (hf.comp hf)) (polyAllF hsame ha (hf.comp ha))
  have hrow : IsPolyTime fun s => rowTest (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyAllF (polyOuter true) (polyPack hf ha) hf)
      (polyAllF (polyOuter false) (polyPack hf ha) hf)
  have hwidth := polyAllF (P := frameCountEq) (polyFrameCountEq hf ha) hn hrows
  have hasc := polyAll2 (P := fun _ p q => decide (rank p < rank q)) hkey hempty hw
    (polyAppend (hw.comp ha) ((polyPack hk hempty).comp polyDelimit))
  have hvalid := combine Bool.and (combine Bool.and (polyNatLt hempty hk)
    (polyNotB (polyNatLt hn hk))) hwidth
  have hrecords := combine Bool.and (combine Bool.and (combine Bool.and
    (polyFrameCountEq hk hw) hasc) (polyAllF hcol (polyPack hn hw) hw)) (polyAllF hrow hw hrows)
  exact combine Bool.and hvalid (combine Bool.or (polyFrameCountEq hempty hrows) hrecords)

private theorem polyVerify : IsPolyTime verify := by
  have hrows := polyDecodable_list (polyDecodable_list polyDecodable_bool)
  have hi := polyDecodable_prod polyDecodable_nat (polyDecodable_prod hrows polyDecodable_nat)
  have hc := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hbits : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hbits
  have hw := polyAfterFrame.comp hbits
  apply polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) (polyRaw hx hw))
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-- **CIRCULAR ONES SUBMATRIX belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem circularOnesSubmatrix_mem_NP :
    circularOnesSubmatrixDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X * (Polynomial.C 6 * Polynomial.X + Polynomial.C 3), verify, polyVerify,
    fun x => ?_⟩
  cases hx : bitDecode (α := MatrixInput) x with
  | none => simp [circularOnesSubmatrixDec, hx, verify]
  | some i =>
    obtain ⟨n, rows, k⟩ := i
    simp only [circularOnesSubmatrixDec, hx, decide_eq_true_eq, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C]
    constructor
    · rintro ⟨hw, f, hi, hr⟩
      refine ⟨_, certificate_bound hx hw hi, ?_⟩
      rw [verify, hx, bitDecode_bitEncode, raw_eq hx (bitDecode_bitEncode _)]
      exact complete hw hi hr
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Record) w with
      | none => simp [verify, hw] at hv
      | some l =>
        apply sound (i := (n, rows, k)) (w := l)
        simpa [verify, hx, hw, raw_eq hx hw] using hv

end MetaMathlibExt.Complexity.NPComplete.CircularOnesSubmatrix
