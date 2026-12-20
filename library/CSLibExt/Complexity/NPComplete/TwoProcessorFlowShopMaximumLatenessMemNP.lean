/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopMaximumLatenessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Data.List.Chain
import Mathlib.Data.List.OfFn

/-!
# TWO-PROCESSOR FLOW-SHOP MAXIMUM LATENESS belongs to NP

The certificate lists one row per job in input order. It records both intervals and the two
sides of the lateness inequality. The verifier checks the four sums with the SUBSET-SUM verifier
and compares the endpoints, without enumerating time slots. Every time in the schedule is at most
that job's due date plus the encoded offset `y⁺`, so each field takes only linearly many
bits, even on inputs with noncanonical binary payloads.

Strictly increasing positive tags distinguish jobs in the all-pairs non-overlap check. This
matters when two different jobs have identical data. A shifted scan checks consecutive tags;
zero is reserved for padding at the two ends of the scan.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopMaximumLateness

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.Karp.SSVerify (ssCheck pick)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Instance := TwoProcessorFlowShopMaximumLatenessInstance
private abbrev Data := ℕ × ℕ × ℕ
private abbrev Times := ℕ × ℕ

/-- Tag, first interval, second interval, and the pair `(C + y⁻, d + y⁺)` to compare. -/
private abbrev Row := ℕ × Times × Times × Times

private abbrev Bits := List Bool

private def pad : Row := (0, (0, 0), (0, 0), (0, 0))

private def nextTag (a b : Row) : Bool := decide (a.1 < b.1) || decide (b.1 = 0)

private def tags (a : Row) (rs : List Row) : Bool :=
  rs.all (fun r => decide (0 < r.1)) &&
    ((a :: rs).zip (rs ++ [pad])).all fun p => nextTag p.1 p.2

private theorem tags_iff (a : Row) (rs : List Row) :
    tags a rs = true ↔ (a :: rs).Pairwise (fun p q => p.1 < q.1) := by
  have : Trans (fun p q : Row => p.1 < q.1) (fun p q : Row => p.1 < q.1)
      (fun p q : Row => p.1 < q.1) := ⟨fun h k => Nat.lt_trans h k⟩
  suffices tags a rs = true ↔ (a :: rs).IsChain (fun p q => p.1 < q.1) from
    this.trans ⟨fun h => h.pairwise, fun h => h.isChain⟩
  induction rs generalizing a with
  | nil => simp [tags, nextTag, pad]
  | cons b rs ih =>
    rw [List.isChain_cons_cons, ← ih]
    simp only [tags, List.all_cons, List.cons_append, List.zip_cons_cons, Bool.and_eq_true,
      nextTag, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨⟨hb, h⟩, hab, ht⟩ => ⟨hab.resolve_right hb.ne', h, ht⟩,
      fun ⟨hab, h, ht⟩ => ⟨⟨Nat.zero_lt_of_lt hab, h⟩, Or.inl hab, ht⟩⟩

/-- Both entries are selected, so the target must be the sum of the two entries. -/
private def total (a b c : ℕ) : Bool := ssCheck (encodeSS [a, b] c) [true, true]

private theorem total_iff (a b c : ℕ) : total a b c = true ↔ a + b = c := by
  simp [total, Cslib.Complexity.Karp.SSVerify.ssCheck_encode, pick]

private def onTime (y : Times) (d : Data) (r : Row) : Bool :=
  total r.2.1.1 d.1 r.2.1.2 && total r.2.2.1.1 d.2.1 r.2.2.1.2 &&
    !decide (r.2.2.1.1 < r.2.1.2) && total r.2.2.1.2 y.2 r.2.2.2.1 &&
    total d.2.2 y.1 r.2.2.2.2 && !decide (r.2.2.2.2 < r.2.2.2.1)

private def apart (p q : Times) : Bool := !decide (q.1 < p.2) || !decide (p.1 < q.2)

private def compatible (p q : Row) : Bool :=
  decide (p.1 = q.1) || (apart p.2.1 q.2.1 && apart p.2.2.1 q.2.2.1)

private def check (i : Instance) (rs : List Row) : Bool :=
  (decide (i.1.length = rs.length) && (i.1.zip rs).all fun z => onTime i.2 z.1 z.2) &&
    tags pad rs && rs.all fun p => rs.all (compatible p)

private theorem check_ofFn (i : Instance) (r : Job i → Row) :
    check i (List.ofFn r) = true ↔
      ((∀ j, onTime i.2 (i.1.get j) (r j) = true) ∧
        ((∀ j, 0 < (r j).1) ∧ ∀ ⦃j k⦄, j < k → (r j).1 < (r k).1)) ∧
        ∀ j k, compatible (r j) (r k) = true := by
  have hz : i.1.zip (List.ofFn r) = List.ofFn (fun j => (i.1.get j, r j)) := by
    apply List.ext_getElem (by simp)
    intro k h₁ h₂
    simp [List.getElem_zip]
  simp only [check, hz, List.length_ofFn, decide_true, Bool.true_and, Bool.and_eq_true,
    tags_iff, List.pairwise_cons, List.pairwise_ofFn, List.all_eq_true,
    List.forall_mem_ofFn_iff, pad]

private theorem sound {i : Instance} {rs : List Row} (h : check i rs = true) :
    TwoProcessorFlowShopMaximumLatenessFeasible i := by
  have hl : i.1.length = rs.length := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1
  let r : Job i → Row := fun j => rs.get (Fin.cast hl j)
  have hr : rs = List.ofFn r := by
    apply List.ext_getElem (by simp [hl])
    intro k h₁ h₂
    simp [r]
  rw [hr, check_ofFn] at h
  obtain ⟨⟨ht, -, htags⟩, hp⟩ := h
  simp only [onTime, Bool.and_eq_true, total_iff, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt] at ht
  have finish₁ (j : Job i) : (r j).2.1.1 + time₁ i j = (r j).2.1.2 := (ht j).1.1.1.1.1
  have finish₂ (j : Job i) : (r j).2.2.1.1 + time₂ i j = (r j).2.2.1.2 := (ht j).1.1.1.1.2
  have mono : StrictMono (fun j => (r j).1) := htags
  have hpair (j k : Job i) (hne : j ≠ k) := by
    have hdiff : (r j).1 ≠ (r k).1 := mono.injective.ne hne
    simpa only [compatible, hdiff, decide_false, Bool.false_or, Bool.and_eq_true, apart,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] using hp j k
  refine ⟨fun j => (r j).2.1.1, fun j => (r j).2.2.1.1, ?_, ?_, ?_, ?_⟩
  · intro j k hjk
    rw [finish₁ j, finish₁ k]
    exact (hpair j k hjk).1
  · intro j k hjk
    rw [finish₂ j, finish₂ k]
    exact (hpair j k hjk).2
  · intro j
    rw [finish₁ j]
    exact (ht j).1.1.1.2
  · intro j
    rw [finish₂ j, dueDate, (ht j).1.1.2, (ht j).1.2]
    exact (ht j).2

private def record (i : Instance) (s t : Job i → ℕ) (j : Job i) : Row :=
  (j.val + 1, (s j, s j + time₁ i j), (t j, t j + time₂ i j),
    (t j + time₂ i j + i.2.2, dueDate i j + i.2.1))

private theorem complete {i : Instance} (h : TwoProcessorFlowShopMaximumLatenessFeasible i) :
    ∃ s t, check i (List.ofFn (record i s t)) = true ∧
      (∀ j, s j + time₁ i j ≤ t j) ∧ ∀ j, t j + time₂ i j + i.2.2 ≤ dueDate i j + i.2.1 := by
  obtain ⟨s, t, h₁, h₂, hf, hl⟩ := h
  refine ⟨s, t, (check_ofFn _ _).2 ⟨⟨?_, ?_, ?_⟩, ?_⟩, hf, hl⟩
  · intro j
    simp only [record, onTime, total_iff, Bool.and_eq_true, Bool.not_eq_true',
      time₁, time₂, dueDate, true_and, and_true]
    exact ⟨decide_eq_false (Nat.not_lt.mpr (hf j)), decide_eq_false (Nat.not_lt.mpr (hl j))⟩
  · exact fun j => Nat.succ_pos _
  · exact fun _ _ h => Nat.succ_lt_succ h
  · intro j k
    by_cases he : j = k
    · simp [he, compatible]
    · simp only [compatible, Bool.or_eq_true, Bool.and_eq_true, apart, Bool.not_eq_true',
        decide_eq_false_iff_not, not_lt]
      exact Or.inr ⟨h₁ j k he, h₂ j k he⟩

/-! ### Reading the checks on arbitrary binary payloads -/

private def times (x : Bits) : Times := (decodeNat (firstFrame x), decodeNat (afterFrame x))

private def jobData (x : Bits) : Data := (decodeNat (firstFrame x), times (afterFrame x))

private def row (x : Bits) : Row :=
  (decodeNat (firstFrame x), times (firstFrame (afterFrame x)),
    times (firstFrame (afterFrame (afterFrame x))), times (afterFrame (afterFrame (afterFrame x))))

private theorem times_eq {x : Bits} {p : Times} (h : bitDecode x = some p) : times x = p := by
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj ha) (Option.some.inj hb)

private theorem jobData_eq {x : Bits} {d : Data} (h : bitDecode x = some d) : jobData x = d := by
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj ha) (times_eq hb)

private theorem row_eq {x : Bits} {r : Row} (h : bitDecode x = some r) : row x = r := by
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  obtain ⟨hp, hq⟩ := decode_pair_fields hb
  obtain ⟨hu, hv⟩ := decode_pair_fields hq
  exact Prod.ext (Option.some.inj ha)
    (Prod.ext (times_eq hp) (Prod.ext (times_eq hu) (times_eq hv)))

private theorem decode_padded {w : Bits} {rs : List Row} (hw : bitDecode w = some rs) :
    bitDecode (w ++ bitEncode [pad]) = some (rs ++ [pad]) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some rs at hw
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp hw
  rw [blocks_decode_sound hps]
  clear hps hw
  rw [List.mapM_eq_some_iff_forall₂] at hm
  induction hm with
  | nil => exact bitDecode_bitEncode _
  | cons hp _ ih =>
    rw [List.map_cons, List.flatten_cons, List.append_assoc, decode_list_delimit, hp, ih]
    rfl

private def rawTags (w : Bits) : Bool :=
  allF (fun _ p => decide (0 < (row p).1)) [] w &&
    all2 (fun _ p q => nextTag (row p) (row q)) [] (delimit (bitEncode pad) ++ w)
      (w ++ bitEncode [pad])

private theorem rawTags_eq {w : Bits} {rs : List Row} (hw : bitDecode w = some rs) :
    rawTags w = tags pad rs := by
  have hpad : bitDecode (delimit (bitEncode pad) ++ w) = some (pad :: rs) := by
    rw [decode_list_delimit, bitDecode_bitEncode, hw]
    rfl
  rw [rawTags, allF_decode (Q := fun r => decide (0 < r.1)) hw (fun _ _ h => by rw [row_eq h]),
    all2_decode (Q := nextTag) hpad (decode_padded hw) (fun _ _ _ _ h k => by
      rw [row_eq h, row_eq k])]
  simp [tags]

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Instance) q.1).isSome && (bitDecode (α := List Row) q.2).isSome &&
    ((all2 (fun y d r => onTime (times y) (jobData d) (row r))
      (afterFrame q.1) (firstFrame q.1) q.2 && rawTags q.2) &&
      allF (fun w p => allF (fun a b => compatible (row a) (row b)) p w) q.2 q.2)

private theorem verify_eq {x w : Bits} {i : Instance} {rs : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rs) : verify (x, w) = check i rs := by
  obtain ⟨hd, hy⟩ := decode_pair_fields hx
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, rawTags_eq hw]
  rw [all2_decode (Q := onTime i.2) hd hw (fun _ _ _ _ h k => by
    rw [times_eq hy, jobData_eq h, row_eq k]),
    allF_decode (Q := fun p => rs.all (compatible p)) hw (fun _ p hp => by
      rw [allF_decode (Q := compatible p) hw (fun _ _ hq => by rw [row_eq hp, row_eq hq])])]
  rfl

/-! ### Polynomial time on the actual encoding -/

private theorem polyTotal {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) : IsPolyTime fun x =>
      total (decodeNat (a x)) (decodeNat (b x)) (decodeNat (c x)) := by
  have norm {f : Bits → Bits} (hf : IsPolyTime f) :
      IsPolyTime fun x => encodeNat (decodeNat (f x)) := by
    simp_rw [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact hf.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hss : IsPolyTime fun x => encodeSS [decodeNat (a x), decodeNat (b x)] (decodeNat (c x)) := by
    simp only [encodeSS, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact polyPack (norm hc) (polyPack (norm ha) ((norm hb).comp polyDelimit))
  exact (polyPair hss (polyConst [true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem polyOnTime : IsPolyTime fun x => onTime (times (firstFrame x))
    (jobData (firstFrame (afterFrame x))) (row (afterFrame (afterFrame x))) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have d := g.comp f
  have r := (g.comp g).comp g
  have p := r.comp f
  have q := (r.comp g).comp f
  have l := (r.comp g).comp g
  have h₁ := polyTotal (p.comp f) (d.comp f) (p.comp g)
  have h₂ := polyTotal (q.comp f) ((d.comp g).comp f) (q.comp g)
  have flow := polyNotB (polyNatLt (q.comp f) (p.comp g))
  have left := polyTotal (q.comp g) (f.comp g) (l.comp f)
  have right := polyTotal ((d.comp g).comp g) (f.comp f) (l.comp g)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and h₁ h₂) flow) left) right) (polyNotB (polyNatLt (l.comp g) (l.comp f)))

private theorem polyRawTags {w : Bits → Bits} (hw : IsPolyTime w) :
    IsPolyTime fun x => rawTags (w x) := by
  have hz := polyConst []
  have hpos : IsPolyTime fun x => decide (0 < (row (afterFrame x)).1) :=
    polyNatLt hz (polyAfterFrame.comp polyFirstFrame)
  have hp := (polyAfterFrame.comp polyFirstFrame).comp polyFirstFrame
  have hq := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hn : IsPolyTime fun x => nextTag (row (firstFrame (afterFrame x)))
      (row (afterFrame (afterFrame x))) := combine Bool.or (polyNatLt hp hq) (polyNatEq hq hz)
  exact combine Bool.and (polyAllF (P := fun _ p => decide (0 < (row p).1)) hpos hz hw)
    (polyAll2 (P := fun _ p q => nextTag (row p) (row q)) hn hz
      (polyPack (polyConst (bitEncode pad)) hw) (polyAppend hw (polyConst (bitEncode [pad]))))

private theorem polyCompatible : IsPolyTime fun x =>
    compatible (row (firstFrame x)) (row (afterFrame x)) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have disj {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
      IsPolyTime fun x => apart (times (u x)) (times (v x)) :=
    combine Bool.or (polyNotB (polyNatLt (hv.comp f) (hu.comp g)))
      (polyNotB (polyNatLt (hu.comp f) (hv.comp g)))
  exact combine Bool.or (polyNatEq (f.comp f) (g.comp f)) (combine Bool.and
    (disj ((f.comp g).comp f) ((g.comp g).comp f))
    (disj (((f.comp g).comp g).comp f) (((g.comp g).comp g).comp f)))

private theorem polyVerify : IsPolyTime verify := by
  have bits : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp bits
  have w := polyAfterFrame.comp bits
  have n := polyDecodable_nat
  have t := polyDecodable_prod n n
  have hi : PolyDecodable Instance := polyDecodable_prod (polyDecodable_list
    (polyDecodable_prod n t)) t
  have hr : PolyDecodable (List Row) := polyDecodable_list (polyDecodable_prod n
    (polyDecodable_prod t (polyDecodable_prod t t)))
  have jobs := polyAll2 (P := fun y d r => onTime (times y) (jobData d) (row r))
    polyOnTime (x.comp polyAfterFrame) (x.comp polyFirstFrame) w
  have inner := polyAllF (P := fun a b => compatible (row a) (row b)) polyCompatible
    polyAfterFrame polyFirstFrame
  have pairs := polyAllF (P := fun ws p => allF (fun a b => compatible (row a) (row b)) p ws)
    inner w w
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ x) (hr _ w))
    (combine Bool.and (combine Bool.and jobs (polyRawTags w)) pairs)) ?_
  rintro ⟨u, v⟩
  have he : bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v := rfl
  simp only [he, verify, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode]

/-! ### Bounding the canonical certificate even for noncanonical inputs -/

private theorem deadline_size {x : Bits} {i : Instance} (hx : bitDecode x = some i) (j : Job i) :
    (dueDate i j + i.2.1).size ≤ x.length + 2 := by
  have field {b : Bits} {v : ℕ} (h : bitDecode b = some v) : v.size ≤ b.length + 1 := by
    have he : decodeNat b = v := Option.some.inj h
    simpa only [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, he] using
      Cslib.Complexity.FramedCNF.length_normalizeNat_le b
  obtain ⟨hd, hy⟩ := decode_pair_fields hx
  have hsum := sum_le_of_decode (fun d : Data => d.2.2.size - 1) (by
    intro b d h
    have hdate := field (decode_pair_fields (decode_pair_fields h).2).2
    have hlen := (length_afterFrame_le (afterFrame b)).trans (length_afterFrame_le b)
    exact Nat.sub_le_iff_le_add.mpr (hdate.trans (Nat.add_le_add_right hlen 1))) hd
  have hdate : (dueDate i j).size - 1 ≤ (firstFrame x).length :=
    (List.le_sum_of_mem (List.mem_map_of_mem (f := fun d : Data => d.2.2.size - 1)
      (List.get_mem i.1 j))).trans hsum
  have hplus := field (decode_pair_fields hy).1
  have := length_frames x
  have := length_frames (afterFrame x)
  have hd' : (dueDate i j).size ≤ x.length + 1 := by omega
  have hy' : i.2.1.size ≤ x.length + 1 := hplus.trans (Nat.add_le_add_right (by omega) 1)
  apply Nat.size_le.mpr
  rw [show x.length + 2 = (x.length + 1) + 1 from rfl, pow_succ, Nat.mul_two]
  exact Nat.add_lt_add (Nat.size_le.mp hd') (Nat.size_le.mp hy')

private theorem length_rows (rs : List Row) (n : ℕ)
    (h : ∀ r ∈ rs, (bitEncode r).length ≤ 17 * n + 8) :
    (bitEncode rs).length ≤ rs.length * (34 * n + 17) := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    have hr := h r List.mem_cons_self
    have ht := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    change (delimit (bitEncode r) ++ bitEncode rs).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul rs.length]
    omega

private theorem certificate_bound {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    {s t : Job i → ℕ} (hf : ∀ j, s j + time₁ i j ≤ t j)
    (hl : ∀ j, t j + time₂ i j + i.2.2 ≤ dueDate i j + i.2.1) :
    (bitEncode (List.ofFn (record i s t))).length ≤ x.length * (34 * (x.length + 2) + 17) := by
  have hn := decoded_fst_list_length_le hx
  refine (length_rows _ (x.length + 2) ?_).trans (Nat.mul_le_mul_right _ ?_)
  · rw [List.forall_mem_ofFn_iff]
    intro j
    have hd := deadline_size hx j
    have flow := hf j
    have late := hl j
    have bound (v : ℕ) (hv : v ≤ dueDate i j + i.2.1) := (Nat.size_le_size hv).trans hd
    have hs := bound (s j) (by omega)
    have he := bound (s j + time₁ i j) (by omega)
    have ht := bound (t j) (by omega)
    have hc := bound (t j + time₂ i j) (by omega)
    have hleft := bound _ late
    have hj : (j.val + 1).size ≤ x.length :=
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans (j.isLt.trans_le hn : j.val < x.length)
    change (delimit (bitEncode (j.val + 1)) ++
      (delimit (bitEncode (s j, s j + time₁ i j)) ++
      (delimit (bitEncode (t j, t j + time₂ i j)) ++
      bitEncode (t j + time₂ i j + i.2.2, dueDate i j + i.2.1)))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  · simpa using hn

/-- **TWO-PROCESSOR FLOW-SHOP MAXIMUM LATENESS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem twoProcessorFlowShopMaximumLateness_mem_NP :
    twoProcessorFlowShopMaximumLatenessDec ∈ Cslib.Complexity.NP := by
  classical
  open Polynomial in
    refine ⟨X * (C 34 * (X + C 2) + C 17), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [twoProcessorFlowShopMaximumLatenessDec, hx, verify]
  | some i =>
    simp only [twoProcessorFlowShopMaximumLatenessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨-, h⟩
      obtain ⟨s, t, hc, hf, hl⟩ := complete h
      refine ⟨bitEncode (List.ofFn (record i s t)), ?_, ?_⟩
      · simpa using certificate_bound hx hf hl
      · rw [verify_eq hx (bitDecode_bitEncode _)]
        exact hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at hv
      | some rs =>
        rw [verify_eq hx hw] at hv
        exact ⟨trivial, sound hv⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopMaximumLateness
