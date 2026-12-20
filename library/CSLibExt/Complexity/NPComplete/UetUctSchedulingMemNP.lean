/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UetUctSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort

/-!
# UET-UCT scheduling belongs to NP

A row `(j, s, t, p)` gives the task, start, a time strictly after the start, and the processor.
The extra time witnesses the communication delay: on an arc crossing processors we require
`s < t < s'`. Taking `t = s + 1` suffices, so only binary comparisons are needed. Strictly
increasing starts along arcs already certify acyclicity.

The verifier compares consecutive task numbers and checks the length against the explicit list
of unit durations. Thus it can check all pairs of rows without ever enumerating the processors
or the slots. The certificate has quadratic bit length even for binary processor and time bounds.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UetUctScheduling

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Row := ℕ × ℕ × ℕ × ℕ

private def fits (m d : ℕ) (r : Row) : Bool :=
  decide (r.2.2.2 < m) && decide (r.2.1 < r.2.2.1) && !decide (d < r.2.2.1)

private def compatible (arc : Bool) (r q : Row) : Bool :=
  (decide (r.1 = q.1) || !decide (r.2.2.2 = q.2.2.2) || !decide (r.2.1 = q.2.1)) &&
    (!arc || (decide (r.2.1 < q.2.1) &&
      (decide (r.2.2.2 = q.2.2.2) || decide (r.2.2.1 < q.2.1))))

private def check (i : UetUctSchedulingInstance) (L : List Row) : Bool :=
  decide (0 < i.1) && i.2.1.all (fun p => decide (p = 1)) &&
    i.2.2.1.all (fun a => decide (a.1 < i.2.1.length) && decide (a.2 < i.2.1.length)) &&
    decide (L.length = i.2.1.length) && decide ((L.map Prod.fst).IsChain (· < ·)) &&
    L.all (fun r => decide (r.1 < i.2.1.length) && fits i.1 i.2.2.2 r) &&
    L.all fun r => L.all fun q => compatible (decide ((r.1, q.1) ∈ i.2.2.1)) r q

private theorem sound {i : UetUctSchedulingInstance} {L : List Row} (h : check i L = true) :
    WellFormed i ∧ UetUctSchedulingFeasible i := by
  simp only [check, fits, compatible, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hm, hu⟩, ha⟩, hl⟩, hc⟩, hr⟩, hp⟩ := h
  have perm : (L.map Prod.fst).Perm (List.range i.2.1.length) := by
    refine (hc.pairwise.nodup.subperm ?_).perm_of_length_le (by simp [hl])
    intro j hj
    obtain ⟨r, hmem, rfl⟩ := List.mem_map.mp hj
    exact List.mem_range.mpr (hr r hmem).1
  have cover (j : Fin i.2.1.length) : ∃ r ∈ L, r.1 = j.val :=
    List.mem_map.mp (perm.symm.subset (List.mem_range.mpr j.isLt))
  choose R hR hid using cover
  let S := fun j => (R j).2.1
  let P := fun j => (⟨(R j).2.2.2, (hr _ (hR j)).2.1.1⟩ : Fin i.1)
  have pair (j k : Fin i.2.1.length) := hp _ (hR j) _ (hR k)
  simp only [hid] at pair
  have strict (j k : Fin i.2.1.length) (a : Arc i j k) : S j < S k :=
    ((pair j k).2.resolve_left (not_not.mpr a)).1
  refine ⟨⟨hm, hu, ha, ?_⟩, S, P, ?_, fun j k a _ => strict j k a, ?_, ?_⟩
  · intro j cycle
    have bad : Relation.TransGen (· < ·) (S j) (S j) :=
      Relation.TransGen.lift (p := (· < ·)) S strict j j cycle
    rw [Relation.transGen_eq_self] at bad
    exact lt_irrefl _ bad
  · intro j k hjk hP
    exact ((pair j k).1.resolve_left fun h' =>
      h'.elim (fun he => hjk (Fin.ext he)) (fun hn => hn (congrArg Fin.val hP)))
  · intro j k a hP
    have gap := (((pair j k).2.resolve_left (not_not.mpr a)).2.resolve_left
      fun he => hP (Fin.ext he))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (hr _ (hR j)).2.1.2 gap)
  · intro j
    exact (hr _ (hR j)).2.1.2.trans_le (le_of_not_gt (hr _ (hR j)).2.2)

private theorem complete {i : UetUctSchedulingInstance} (hw : WellFormed i)
    (hf : UetUctSchedulingFeasible i) : ∃ L, check i L = true := by
  obtain ⟨S, P, disjoint, same, diff, deadline⟩ := hf
  let R : Fin i.2.1.length → Row := fun j => (j.val, S j, S j + 1, (P j).val)
  have ids : (List.ofFn R).map Prod.fst = List.range i.2.1.length := by
    apply List.ext_getElem <;> simp [R]
  refine ⟨List.ofFn R, ?_⟩
  simp only [check, ids, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.length_ofFn, List.forall_mem_ofFn_iff]
  refine ⟨⟨⟨⟨⟨⟨hw.1, hw.2.1⟩, hw.2.2.1⟩, trivial⟩, List.pairwise_lt_range.isChain⟩, ?_⟩, ?_⟩
  · intro j
    simpa [fits, R] using (show S j < i.2.2.2 from deadline j)
  · intro j k
    simp only [R, compatible, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, Fin.val_inj]
    constructor
    · by_cases h : j = k
      · exact Or.inl (Or.inl h)
      by_cases he : P j = P k
      · exact Or.inr (disjoint j k h he)
      · exact Or.inl (Or.inr he)
    · by_cases a : Arc i j k
      · right
        by_cases he : P j = P k
        · exact ⟨same j k a he, Or.inl he⟩
        · exact ⟨lt_trans (Nat.lt_succ_self _) (diff j k a he), Or.inr (diff j k a he)⟩
      · exact Or.inl a

/-! ### The verifier on frames -/

private abbrev Bits := List Bool

private def row (r : Bits) : Row :=
  (decodeNat (firstFrame r), decodeNat (firstFrame (afterFrame r)),
    decodeNat (firstFrame (afterFrame (afterFrame r))),
    decodeNat (afterFrame (afterFrame (afterFrame r))))

private theorem row_eq {r : Bits} {e : Row} (h : bitDecode r = some e) : row r = e := by
  obtain ⟨hj, h₁⟩ := decode_pair_fields h
  obtain ⟨hs, h₂⟩ := decode_pair_fields h₁
  obtain ⟨ht, hp⟩ := decode_pair_fields h₂
  exact Prod.ext (Option.some.inj hj) (Prod.ext (Option.some.inj hs)
    (Prod.ext (Option.some.inj ht) (Option.some.inj hp)))

/-- The last row faces an empty sentinel, which cannot itself encode a row. -/
private def ordered (_ r q : Bits) : Bool := q.isEmpty || decide ((row r).1 < (row q).1)

private theorem ordered_zip {bs : List Bits} {L : List Row}
    (h : List.Forall₂ (fun b e => bitDecode b = some e) bs L) :
    ((bs.zip (bs ++ [[]]).tail).all fun p => ordered [] p.1 p.2) =
      decide ((L.map Prod.fst).IsChain (· < ·)) := by
  induction h with
  | nil => simp
  | @cons r e bs L hr h ih =>
    cases h with
    | nil => simp [ordered]
    | @cons q f cs M hq _ =>
      have hn : q.isEmpty = false := by
        cases q with
        | nil => exact nomatch (show (none : Option Row) = some f from hq)
        | cons => rfl
      simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.all_cons,
        List.map_cons, List.isChain_cons_cons] at ih ⊢
      rw [ih, ordered, hn, Bool.false_or, row_eq hr, row_eq hq]
      simp

private theorem ordered_eq {w : Bits} {L : List Row} (hw : bitDecode w = some L) :
    all2 ordered [] w (afterFrame (w ++ delimit [])) =
      decide ((L.map Prod.fst).IsChain (· < ·)) := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  rw [blocks_decode_sound hb]
  have shift : afterFrame ((bs.map delimit).flatten ++ delimit []) =
      ((bs ++ [[]]).tail.map delimit).flatten := by
    cases bs with
    | nil => rfl
    | cons => simp [afterFrame_delimit]
  rw [shift, all2_frames, ordered_zip (List.mapM_eq_some_iff_forall₂.mp hm)]
  simp

private def tasks (x : Bits) : Bits := firstFrame (afterFrame x)

private def arcs (x : Bits) : Bits := firstFrame (afterFrame (afterFrame x))

private def arcInRange (ts a : Bits) : Bool :=
  frameLt (firstFrame a) ts && frameLt (afterFrame a) ts

private def rowOk (x r : Bits) : Bool :=
  frameLt (firstFrame r) (tasks x) && fits (decodeNat (firstFrame x))
    (decodeNat (afterFrame (afterFrame (afterFrame x)))) (row r)

private def sameArc (p a : Bits) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame a)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame a))

/-- The context holds the first row followed by the arc list. -/
private def pairOk (c q : Bits) : Bool :=
  compatible (anyF sameArc (delimit (firstFrame (firstFrame c)) ++ firstFrame q) (afterFrame c))
    (row (firstFrame c)) (row q)

private def againstAll (c r : Bits) : Bool :=
  allF pairOk (delimit r ++ firstFrame c) (afterFrame c)

private def raw (x w : Bits) : Bool :=
  decide (0 < decodeNat (firstFrame x)) &&
    allF (fun _ p => decide (decodeNat p = 1)) [] (tasks x) &&
    allF arcInRange (tasks x) (arcs x) && all2 (fun _ _ _ => true) [] w (tasks x) &&
    all2 ordered [] w (afterFrame (w ++ delimit [])) && allF rowOk x w &&
    allF againstAll (delimit (arcs x) ++ w) w

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := UetUctSchedulingInstance) q.1).isSome &&
    (bitDecode (α := List Row) q.2).isSome && raw q.1 q.2

private theorem anyArc_eq {a : Bits} {A : List (ℕ × ℕ)} (ha : bitDecode a = some A)
    (j k : Bits) : anyF sameArc (delimit j ++ k) a = decide ((decodeNat j, decodeNat k) ∈ A) := by
  rw [anyF_decode (Q := fun e => decide (decodeNat j = e.1) && decide (decodeNat k = e.2))
    ha (fun b e hb => by
      obtain ⟨hs, ht⟩ := decode_pair_fields hb
      have hs' : decodeNat (firstFrame b) = e.1 := Option.some.inj hs
      have ht' : decodeNat (afterFrame b) = e.2 := Option.some.inj ht
      rw [sameArc, firstFrame_delimit, afterFrame_delimit, hs', ht'])]
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨e, he, hj, hk⟩ => by rw [hj, hk]; exact he, fun h => ⟨_, h, rfl, rfl⟩⟩

private theorem raw_eq {x w : Bits} {i : UetUctSchedulingInstance} {L : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some L) : raw x w = check i L := by
  obtain ⟨hm, hx₁⟩ := decode_pair_fields hx
  obtain ⟨ht, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨ha, hd⟩ := decode_pair_fields hx₂
  change bitDecode (tasks x) = some i.2.1 at ht
  change bitDecode (arcs x) = some i.2.2.1 at ha
  have em : decodeNat (firstFrame x) = i.1 := Option.some.inj hm
  have ed : decodeNat (afterFrame (afterFrame (afterFrame x))) = i.2.2.2 := Option.some.inj hd
  have he (r : Bits) (e : Row) (hr : bitDecode r = some e) : decodeNat (firstFrame r) = e.1 :=
    congrArg Prod.fst (row_eq hr)
  have len : all2 (fun _ _ _ => true) [] w (tasks x) = decide (L.length = i.2.1.length) := by
    rw [all2_decode (Q := fun _ _ => true) hw ht (fun _ _ _ _ _ _ => rfl)]
    simp
  unfold raw check
  rw [em, len, ordered_eq hw, allF_decode ht (fun p n hp => by
    have en : decodeNat p = n := Option.some.inj hp
    rw [en]), allF_decode ha (fun b e hb => by
      obtain ⟨hs, hu⟩ := decode_pair_fields hb
      have es : decodeNat (firstFrame b) = e.1 := Option.some.inj hs
      have eu : decodeNat (afterFrame b) = e.2 := Option.some.inj hu
      rw [arcInRange, frameLt_decode ht, frameLt_decode ht, es, eu]),
    allF_decode hw (fun r e hr => by
      rw [rowOk, frameLt_decode ht, he r e hr, em, ed, row_eq hr]),
    allF_decode hw (fun r e hr => by
      rw [againstAll, firstFrame_delimit, afterFrame_delimit,
        allF_decode hw (fun q f hq => by
          rw [pairOk, firstFrame_delimit, afterFrame_delimit, anyArc_eq ha,
            he r e hr, he q f hq, row_eq hr, row_eq hq])])]

/-! ### Polynomial time on the actual encoding -/

private theorem polyPairOk : IsPolyTime fun s => pairOk (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have edge : IsPolyTime fun s => sameArc (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (F.comp F) (A.comp F)) (polyNatEq (F.comp A) (A.comp A))
  have r := F.comp F
  have j := r.comp F
  have k := A.comp F
  have present := polyAnyF edge (polyPack j k) (F.comp A)
  have s := (r.comp A).comp F
  have u := (A.comp A).comp F
  have t := ((r.comp A).comp A).comp F
  have proc := polyNatEq (((r.comp A).comp A).comp A) (((A.comp A).comp A).comp A)
  exact combine Bool.and
    (combine Bool.or (combine Bool.or (polyNatEq j k) (polyNotB proc)) (polyNotB (polyNatEq s u)))
    (combine Bool.or (polyNotB present)
      (combine Bool.and (polyNatLt s u) (combine Bool.or proc (polyNatLt t u))))

private theorem polyRaw {X W : Bits → Bits} (hX : IsPolyTime X) (hW : IsPolyTime W) :
    IsPolyTime fun s => raw (X s) (W s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have nil := polyConst []
  have ts := (hX.comp A).comp F
  have es := ((hX.comp A).comp A).comp F
  have unit : IsPolyTime fun s => decide (decodeNat (afterFrame s) = 1) :=
    polyNatEq A (polyConst [true])
  have arc : IsPolyTime fun s => arcInRange (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt (A.comp F) F) (polyFrameLt (A.comp A) F)
  have yes : IsPolyTime fun _ : Bits => true := nil.comp polyIsEmpty
  have len := polyAll2 (P := fun _ _ _ => true) yes nil hW ts
  have ord : IsPolyTime fun s => ordered (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or ((A.comp A).comp polyIsEmpty)
      (polyNatLt ((A.comp F).comp F) ((A.comp A).comp F))
  have sorted := polyAll2 ord nil hW ((StreamScan.polyAppend hW (polyConst (delimit []))).comp A)
  have t := ((A.comp A).comp A).comp F
  have d := ((F.comp A).comp A).comp A
  have each : IsPolyTime fun s => rowOk (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt (A.comp F) ((F.comp A).comp F))
      (combine Bool.and (combine Bool.and (polyNatLt (((A.comp A).comp A).comp A) (F.comp F))
        (polyNatLt ((A.comp A).comp F) t)) (polyNotB (polyNatLt d t)))
  have pairs : IsPolyTime fun s => againstAll (firstFrame s) (afterFrame s) :=
    polyAllF polyPairOk (polyPack A (F.comp F)) (F.comp A)
  have base := combine Bool.and (polyNatLt nil (hX.comp F))
    (polyAllF (P := fun _ p => decide (decodeNat p = 1)) unit nil ts)
  have valid := combine Bool.and (combine Bool.and base (polyAllF arc ts es)) len
  exact combine Bool.and (combine Bool.and (combine Bool.and valid sorted) (polyAllF each hX hW))
    (polyAllF pairs (polyPack es hW) hW)

private theorem polyVerify : IsPolyTime verify := by
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have n := polyDecodable_nat
  have inst : PolyDecodable UetUctSchedulingInstance :=
    polyDecodable_prod n (polyDecodable_prod (polyDecodable_list n)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod n n)) n))
  have cert : PolyDecodable (List Row) :=
    polyDecodable_list (polyDecodable_prod n (polyDecodable_prod n (polyDecodable_prod n n)))
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ x) (cert _ w)) (polyRaw x w)) ?_
  rintro ⟨a, b⟩
  have split : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp only [split, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### A quadratic witness bound -/

private theorem short {x : Bits} {i : UetUctSchedulingInstance} {L : List Row}
    (hx : bitDecode x = some i) (h : check i L = true) :
    (bitEncode L).length ≤ 21 * (x.length + 1) ^ 2 := by
  obtain ⟨m, ts, es, d⟩ := i
  obtain ⟨M, a, rfl, hm, ha⟩ := decoded_pair_parts hx
  obtain ⟨T, b, rfl, ht, hb⟩ := decoded_pair_parts ha
  obtain ⟨E, D, rfl, _, hd⟩ := decoded_pair_parts hb
  set y := (delimit M ++ (delimit T ++ (delimit E ++ D))).length + 1 with hy
  simp only [List.length_append, length_delimit] at hy
  have hn := decoded_list_length_le ht
  have hM := Cslib.Complexity.FramedCNF.length_normalizeNat_le M
  have hD := Cslib.Complexity.FramedCNF.length_normalizeNat_le D
  have em : decodeNat M = m := Option.some.inj hm
  have ed : decodeNat D = d := Option.some.inj hd
  simp only [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.length_encodeNat, em, ed] at hM hD
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, fits,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨-, hl⟩, -⟩, rows⟩, -⟩ := h
  have small (r : Row) (hr : r ∈ L) : (delimit (bitEncode r)).length ≤ 21 * y := by
    obtain ⟨hj, ⟨hp, hs⟩, ht'⟩ := rows r hr
    have h₁ : r.1.size ≤ r.1 := Nat.size_le.mpr Nat.lt_two_pow_self
    have h₂ := Nat.size_le_size (hs.le.trans (le_of_not_gt ht'))
    have h₃ := Nat.size_le_size (le_of_not_gt ht')
    have h₄ := Nat.size_le_size hp.le
    change (delimit (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++
      (delimit (bitEncode r.2.2.1) ++ bitEncode r.2.2.2)))).length ≤ _
    simp only [length_delimit, List.length_append, BinaryNatEncoding.length_bitEncode]
    omega
  have total : (bitEncode L).length ≤ L.length * (21 * y) := by
    clear hl
    clear rows
    induction L with
    | nil => exact Nat.zero_le _
    | cons r L ih =>
      have ht' := ih (fun q hq => small q (List.mem_cons_of_mem r hq))
      change (delimit (bitEncode r) ++ bitEncode L).length ≤ _
      rw [List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add ht' (small r List.mem_cons_self)
  calc (bitEncode L).length ≤ L.length * (21 * y) := total
    _ ≤ y * (21 * y) := Nat.mul_le_mul_right _ (by omega)
    _ = 21 * y ^ 2 := by rw [sq, mul_left_comm]

/-- **UET-UCT SCHEDULING (UNIT COMMUNICATION DELAYS) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem uetUctScheduling_mem_NP :
    uetUctSchedulingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 21 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := UetUctSchedulingInstance) x with
  | none => simp [uetUctSchedulingDec, hx, verify]
  | some i =>
    simp only [uetUctSchedulingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨L, h⟩ := complete hw hf
      refine ⟨bitEncode L, by simpa using short hx h, ?_⟩
      simp [verify, hx, bitDecode_bitEncode, raw_eq hx (bitDecode_bitEncode L), h]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at hv
      | some L => exact sound (L := L) (by simpa [verify, hx, hw, raw_eq hx hw] using hv)

end MetaMathlibExt.Complexity.NPComplete.UetUctScheduling
