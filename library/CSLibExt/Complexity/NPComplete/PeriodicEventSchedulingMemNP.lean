/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PeriodicEventSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# PERIODIC EVENT SCHEDULING belongs to NP

The number of events is binary. Instead of listing all their times, a certificate lists
rows `(event, time, positive shifts, negative shifts)` for activity endpoints. Rows for the
same event must agree on the time but may carry different shifts, even for parallel activities.
Each activity selects two rows and uses the source row's shifts to exhibit its tension.
Isolated events need no rows. Two rows per activity suffice.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PeriodicEventScheduling

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.FramedCNF
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Arc := ℕ × ℕ × (ℕ × ℕ) × (ℕ × ℕ)
private abbrev Row := ℕ × ℕ × ℕ × ℕ
private abbrev Bits := List Bool

-- Cross-add the negative parts so both comparisons are on naturals.
private def fits (T : ℕ) (a : Arc) (r s : Row) : Bool :=
  let p := s.2.1 + T * r.2.2.1
  let m := r.2.1 + T * r.2.2.2
  decide (r.1 = a.1) && decide (s.1 = a.2.1) &&
    !decide (p + a.2.2.1.2 < m + a.2.2.1.1) && !decide (m + a.2.2.2.1 < p + a.2.2.2.2)

private def check (n T : ℕ) (as : List Arc) (rs : List Row) : Bool :=
  decide (0 < T) &&
    (rs.all fun r => decide (r.2.1 < T) &&
      rs.all fun s => !decide (r.1 = s.1) || decide (r.2.1 = s.2.1)) &&
    (as.all fun a => decide (a.1 < n) && decide (a.2.1 < n) && !decide (a.1 = a.2.1) &&
      rs.any fun r => rs.any (fits T a r))

private theorem check_iff {n T : ℕ} {as : List Arc} {rs : List Row} :
    check n T as rs = true ↔ WellFormed (n, T, as) ∧
      (∀ r ∈ rs, r.2.1 < T ∧ ∀ s ∈ rs, r.1 = s.1 → r.2.1 = s.2.1) ∧
      ∀ a ∈ as, ∃ r ∈ rs, ∃ s ∈ rs, fits T a r s = true := by
  simp only [check, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true,
    ← imp_iff_not_or, and_assoc, forall_and]
  tauto

private theorem sound {n T : ℕ} {as : List Arc} {rs : List Row}
    (h : check n T as rs = true) :
    WellFormed (n, T, as) ∧ PeriodicEventSchedulingFeasible (n, T, as) := by
  classical
  obtain ⟨hw, ht, ha⟩ := check_iff.mp h
  let present (v : ℕ) := ∃ r ∈ rs, r.1 = v
  let π (v : ℕ) := if hv : present v then hv.choose.2.1 else 0
  have time (r : Row) (hr : r ∈ rs) : π r.1 = r.2.1 := by
    have hv : present r.1 := ⟨r, hr, rfl⟩
    unfold π
    rw [dite_eq_left hv]
    exact (ht _ hv.choose_spec.1).2 r hr hv.choose_spec.2
  refine ⟨hw, π, fun v _ => ?_, fun a hmem => ?_⟩
  · unfold π
    split
    · rename_i hv
      exact (ht _ hv.choose_spec.1).1
    · exact hw.1
  · obtain ⟨r, hr, s, hs, hf⟩ := ha a hmem
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt] at hf
    obtain ⟨⟨⟨hi, hj⟩, hl⟩, hu⟩ := hf
    rw [← hi, ← hj, time r hr, time s hs]
    refine ⟨((s.2.1 + T * r.2.2.1 : ℕ) : ℤ) - (r.2.1 + T * r.2.2.2 : ℕ),
      by omega, by omega, ?_⟩
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    refine ⟨(r.2.2.1 : ℤ) - r.2.2.2, ?_⟩
    simp only [Nat.cast_add, Nat.cast_mul, mul_sub]
    omega

-- Noncanonical binary fields may acquire one extra bit on normalization.
private theorem input_bounds {x : Bits} {n T : ℕ} {as : List Arc}
    (hx : bitDecode x = some (n, T, as)) :
    as.length ≤ x.length ∧ n < 2 ^ (x.length + 1) ∧ T < 2 ^ (x.length + 1) ∧
      ∀ a ∈ as, a.2.2.1.2 < 2 ^ (x.length + 1) ∧ a.2.2.2.1 < 2 ^ (x.length + 1) := by
  have fieldSize (b : Bits) (v : ℕ) (h : bitDecode b = some v) : v.size ≤ b.length + 1 := by
    change some (decodeNat b) = some v at h
    rw [← Option.some.inj h, ← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
    exact length_normalizeNat_le b
  obtain ⟨bn, rest, rfl, hn, hrest⟩ := decoded_pair_parts hx
  obtain ⟨bt, ba, rfl, ht, ha⟩ := decoded_pair_parts hrest
  have hs := sum_le_of_decode (fun a : Arc => max a.2.2.1.2.size a.2.2.2.1.size - 1) (by
    rintro b ⟨i, j, ⟨u, v⟩, p, q⟩ h
    obtain ⟨_, _, rfl, _, h⟩ := decoded_pair_parts h
    obtain ⟨_, _, rfl, _, h⟩ := decoded_pair_parts h
    obtain ⟨_, _, rfl, hl, hu⟩ := decoded_pair_parts h
    obtain ⟨_, _, rfl, _, hl⟩ := decoded_pair_parts hl
    obtain ⟨_, _, rfl, hu, _⟩ := decoded_pair_parts hu
    have := fieldSize _ _ hl
    have := fieldSize _ _ hu
    simp only [List.length_append, length_delimit]
    omega) ha
  have := fieldSize _ _ hn
  have := fieldSize _ _ ht
  have := decoded_list_length_le ha
  simp only [List.length_append, length_delimit, ← Nat.size_le]
  refine ⟨by omega, by omega, by omega, fun a h => ?_⟩
  have he := List.le_sum_of_mem (List.mem_map_of_mem
    (f := fun a : Arc => max a.2.2.1.2.size a.2.2.2.1.size - 1) h)
  have he' := he.trans hs
  constructor <;> omega

private theorem row_length {b : ℕ} {r : Row} (hi : r.1 < 2 ^ b) (ht : r.2.1 < 2 ^ b)
    (hp : r.2.2.1 < 2 ^ (b + 1)) (hm : r.2.2.2 < 2 ^ (b + 1)) :
    (bitEncode r).length ≤ 7 * b + 6 := by
  change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++
    bitEncode r.2.2)).length ≤ _
  rw [List.length_append, List.length_append, length_delimit, length_delimit,
    BinaryNatEncoding.length_bitEncode, BinaryNatEncoding.length_bitEncode,
    BinaryNatEncoding.bitEncode_pair_nat_length]
  simp only [← Nat.size_le] at hi ht hp hm
  omega

private theorem certificate {n T b : ℕ} (hn : n < 2 ^ b) (ht : T < 2 ^ b)
    {as : List Arc} (hb : ∀ a ∈ as, a.2.2.1.2 < 2 ^ b ∧ a.2.2.2.1 < 2 ^ b)
    (hw : WellFormed (n, T, as)) (hf : PeriodicEventSchedulingFeasible (n, T, as)) :
    ∃ rs : List Row, (bitEncode rs).length ≤ as.length * (28 * b + 26) ∧
      check n T as rs = true := by
  obtain ⟨π, hπ, tension⟩ := hf
  obtain ⟨hT, ends⟩ := hw
  change 0 < T at hT
  suffices ∃ rs : List Row, (bitEncode rs).length ≤ as.length * (28 * b + 26) ∧
      (∀ r ∈ rs, r.2.1 = π r.1 ∧ r.1 < n) ∧
      ∀ a ∈ as, ∃ r ∈ rs, ∃ s ∈ rs, fits T a r s = true by
    obtain ⟨rs, hl, hr, ha⟩ := this
    refine ⟨rs, hl, check_iff.mpr ⟨⟨hT, ends⟩, fun r h => ?_, ha⟩⟩
    rw [(hr r h).1]
    exact ⟨hπ _ (hr r h).2, fun s hs e => e ▸ (hr s hs).1.symm⟩
  dsimp only at ends tension hπ
  induction as with
  | nil => exact ⟨[], Nat.zero_le _, by simp, by simp⟩
  | cons a as ih =>
    obtain ⟨rs, hl, hr, ha⟩ := ih (fun d h => hb d (List.mem_cons_of_mem _ h))
      (fun d h => tension d (List.mem_cons_of_mem _ h))
      (fun d h => ends d (List.mem_cons_of_mem _ h))
    obtain ⟨hi, hj, _⟩ := ends a List.mem_cons_self
    obtain ⟨x, hx, hy, hz⟩ := tension a List.mem_cons_self
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hz.symm
    have hti := hπ _ hi
    have htj := hπ _ hj
    obtain ⟨hlo, hup⟩ := hb a List.mem_cons_self
    have hk' : k.natAbs < 2 ^ (b + 1) := by
      have hm : k.natAbs ≤ ((T : ℤ) * k).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.le_mul_of_pos_left _ hT
      rw [← hk] at hm
      rw [pow_succ]
      omega
    let r : Row := (a.1, π a.1, k.toNat, (-k).toNat)
    let s : Row := (a.2.1, π a.2.1, 0, 0)
    refine ⟨r :: s :: rs, ?_, ?_, ?_⟩
    · have lr : (bitEncode r).length ≤ 7 * b + 6 :=
        row_length (hi.trans hn) (hti.trans ht) (by dsimp [r]; omega) (by dsimp [r]; omega)
      have ls : (bitEncode s).length ≤ 7 * b + 6 :=
        row_length (hj.trans hn) (htj.trans ht) (by dsimp [s]; omega) (by dsimp [s]; omega)
      simp only [Cslib.Complexity.DenseSAT.Converter.bitEncode_cons, List.length_append,
        length_delimit, List.length_cons]
      rw [Nat.succ_mul as.length]
      omega
    · rw [List.forall_mem_cons, List.forall_mem_cons]
      exact ⟨⟨rfl, hi⟩, ⟨rfl, hj⟩, hr⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · refine ⟨r, by simp, s, by simp, ?_⟩
        have he : k = (k.toNat : ℤ) - (-k).toNat := by omega
        rw [he, mul_sub, ← Nat.cast_mul, ← Nat.cast_mul] at hk
        simp [fits, r, s]
        omega
      · obtain ⟨u, hu, v, hv, huv⟩ := ha d hd
        exact ⟨u, by simp [hu], v, by simp [hv], huv⟩

/-! ### Checking the actual bit strings

The frame loops pass the input and certificate through their context, adding one frame for
an activity or source row when descending into a nested loop. The outer decoding guards
validate every product and list before the projections are used for correctness.
-/

private def readRow (r : Bits) : Row :=
  (decodeNat (firstFrame r), decodeNat (firstFrame (afterFrame r)),
    decodeNat (firstFrame (afterFrame (afterFrame r))),
    decodeNat (afterFrame (afterFrame (afterFrame r))))

private def readArc (a : Bits) : Arc :=
  let lo := firstFrame (afterFrame (afterFrame a))
  let hi := afterFrame (afterFrame (afterFrame a))
  (decodeNat (firstFrame a), decodeNat (firstFrame (afterFrame a)),
    (decodeNat (firstFrame lo), decodeNat (afterFrame lo)),
    (decodeNat (firstFrame hi), decodeNat (afterFrame hi)))

private def agrees (r s : Bits) : Bool :=
  !decide ((readRow r).1 = (readRow s).1) || decide ((readRow r).2.1 = (readRow s).2.1)

private def rowTest (c r : Bits) : Bool :=
  decide ((readRow r).2.1 < decodeNat (firstFrame (afterFrame (firstFrame c)))) &&
    allF agrees r (afterFrame c)

private def destTest (c s : Bits) : Bool :=
  fits (decodeNat (afterFrame (afterFrame c))) (readArc (firstFrame (afterFrame c)))
    (readRow (firstFrame c)) (readRow s)

private def sourceTest (c r : Bits) : Bool :=
  anyF destTest (delimit r ++ firstFrame c) (afterFrame c)

private def arcTest (c a : Bits) : Bool :=
  let n := decodeNat (firstFrame (firstFrame c))
  let t := firstFrame (afterFrame (firstFrame c))
  let w := afterFrame c
  decide ((readArc a).1 < n) && decide ((readArc a).2.1 < n) &&
    !decide ((readArc a).1 = (readArc a).2.1) &&
    anyF sourceTest (delimit (delimit a ++ t) ++ w) w

private def verify (x w : Bits) : Bool :=
  (bitDecode (α := PeriodicEventSchedulingInstance) x).isSome &&
    (bitDecode (α := List Row) w).isSome &&
    (decide (0 < decodeNat (firstFrame (afterFrame x))) &&
      allF rowTest (delimit x ++ w) w && allF arcTest (delimit x ++ w) (afterFrame (afterFrame x)))

private theorem readRow_eq {b : Bits} {r : Row} (h : bitDecode b = some r) : readRow b = r := by
  obtain ⟨hi, h⟩ := decode_pair_fields h
  obtain ⟨ht, h⟩ := decode_pair_fields h
  obtain ⟨hp, hm⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj hi) (Prod.ext (Option.some.inj ht)
    (Prod.ext (Option.some.inj hp) (Option.some.inj hm)))

private theorem readArc_eq {b : Bits} {a : Arc} (h : bitDecode b = some a) : readArc b = a := by
  obtain ⟨hi, h⟩ := decode_pair_fields h
  obtain ⟨hj, h⟩ := decode_pair_fields h
  obtain ⟨hl, hu⟩ := decode_pair_fields h
  obtain ⟨hlp, hlm⟩ := decode_pair_fields hl
  obtain ⟨hup, hum⟩ := decode_pair_fields hu
  exact Prod.ext (Option.some.inj hi) (Prod.ext (Option.some.inj hj)
    (Prod.ext (Prod.ext (Option.some.inj hlp) (Option.some.inj hlm))
      (Prod.ext (Option.some.inj hup) (Option.some.inj hum))))

private theorem verify_eq {x w : Bits} {n T : ℕ} {as : List Arc} {rs : List Row}
    (hx : bitDecode x = some (n, T, as)) (hw : bitDecode w = some rs) :
    verify x w = check n T as rs := by
  obtain ⟨hn, h⟩ := decode_pair_fields hx
  obtain ⟨ht, ha⟩ := decode_pair_fields h
  change some (decodeNat _) = some n at hn
  change some (decodeNat _) = some T at ht
  replace hn := Option.some.inj hn
  replace ht := Option.some.inj ht
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, ht, check]
  congr 1
  · congr 1
    apply allF_decode hw
    intro b r hr
    simp only [rowTest, firstFrame_delimit, afterFrame_delimit, readRow_eq hr, ht]
    congr 1
    apply allF_decode hw
    intro d s hs
    rw [agrees, readRow_eq hr, readRow_eq hs]
  · apply allF_decode ha
    intro b a hb
    simp only [arcTest, firstFrame_delimit, afterFrame_delimit, hn, readArc_eq hb]
    congr 1
    apply anyF_decode hw
    intro d r hr
    simp only [sourceTest, firstFrame_delimit, afterFrame_delimit]
    apply anyF_decode hw
    intro e s hs
    simp only [destTest, firstFrame_delimit, afterFrame_delimit, ht, readArc_eq hb,
      readRow_eq hr, readRow_eq hs]

private theorem polyDest : IsPolyTime fun b => destTest (firstFrame b) (afterFrame b) := by
  have r := polyFirstFrame.comp polyFirstFrame
  have s := polyAfterFrame
  have a := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
  have t := (polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame
  have lo := ((a.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have hi := ((a.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  have shifts := (r.comp polyAfterFrame).comp polyAfterFrame
  have p := polyEncodeAdd ((s.comp polyAfterFrame).comp polyFirstFrame)
    (polyEncodeMul t (shifts.comp polyFirstFrame))
  have m := polyEncodeAdd ((r.comp polyAfterFrame).comp polyFirstFrame)
    (polyEncodeMul t (shifts.comp polyAfterFrame))
  have lower := polyNotB (polyNatLt (polyEncodeAdd p (lo.comp polyAfterFrame))
    (polyEncodeAdd m (lo.comp polyFirstFrame)))
  have upper := polyNotB (polyNatLt (polyEncodeAdd m (hi.comp polyFirstFrame))
    (polyEncodeAdd p (hi.comp polyAfterFrame)))
  have src := polyNatEq (r.comp polyFirstFrame) (a.comp polyFirstFrame)
  have dst := polyNatEq (s.comp polyFirstFrame) ((a.comp polyAfterFrame).comp polyFirstFrame)
  convert combine Bool.and (combine Bool.and (combine Bool.and src dst) lower) upper using 2 with b
  simp only [Function.comp_apply, decode_encodeNat]
  rfl

private theorem polyArc : IsPolyTime fun b => arcTest (firstFrame b) (afterFrame b) := by
  have source : IsPolyTime fun b => sourceTest (firstFrame b) (afterFrame b) :=
    polyAnyF (P := destTest) polyDest (polyPack polyAfterFrame
      (polyFirstFrame.comp polyFirstFrame)) (polyFirstFrame.comp polyAfterFrame)
  have x := polyFirstFrame.comp polyFirstFrame
  have w := polyFirstFrame.comp polyAfterFrame
  have n := x.comp polyFirstFrame
  have t := (x.comp polyAfterFrame).comp polyFirstFrame
  have i := polyAfterFrame.comp polyFirstFrame
  have j := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt i n) (polyNatLt j n))
    (polyNotB (polyNatEq i j))) (polyAnyF (P := sourceTest) source
      (polyPack (polyPack polyAfterFrame t) w) w)

private theorem polyRow : IsPolyTime fun b => rowTest (firstFrame b) (afterFrame b) := by
  have x := polyFirstFrame.comp polyFirstFrame
  have w := polyFirstFrame.comp polyAfterFrame
  have t := (x.comp polyAfterFrame).comp polyFirstFrame
  have time := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have agree : IsPolyTime fun b => agrees (firstFrame b) (afterFrame b) :=
    combine Bool.or (polyNotB (polyNatEq x (polyAfterFrame.comp polyFirstFrame)))
      (polyNatEq (w.comp polyFirstFrame) time)
  exact combine Bool.and (polyNatLt time t) (polyAllF (P := agrees) agree polyAfterFrame w)

private theorem polyVerify : IsPolyTime fun q : Bits × Bits => verify q.1 q.2 := by
  have unframe : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have t := (x.comp polyAfterFrame).comp polyFirstFrame
  have as := (x.comp polyAfterFrame).comp polyAfterFrame
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have arc := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod pair pair))
  have row := polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat pair)
  have dx := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list arc)) _ x
  have dw := polyDecodable_list row _ w
  have rows := polyAllF (P := rowTest) polyRow (polyPack x w) w
  have arcs := polyAllF (P := arcTest) polyArc (polyPack x w) as
  refine polyFromRaw (combine Bool.and (combine Bool.and dx dw)
    (combine Bool.and (combine Bool.and (polyNatLt (polyConst []) t) rows) arcs)) ?_
  rintro ⟨u, v⟩
  have he : bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v := rfl
  simp only [Function.comp_apply, he, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

/-- **PERIODIC EVENT SCHEDULING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem periodicEventScheduling_mem_NP :
    periodicEventSchedulingDec ∈ Cslib.Complexity.NP := by
  classical
  open Polynomial in
    refine ⟨X * (C 28 * (X + 1) + C 26), fun q => verify q.1 q.2, polyVerify, fun x => ?_⟩
  unfold periodicEventSchedulingDec
  cases hx : bitDecode (α := PeriodicEventSchedulingInstance) x with
  | none => simp [verify, hx]
  | some i =>
    obtain ⟨n, T, as⟩ := i
    simp only [decide_eq_true_eq, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_one]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨hl, hn, ht, hb⟩ := input_bounds hx
      obtain ⟨rs, hr, hc⟩ := certificate hn ht hb hw hf
      exact ⟨bitEncode rs, hr.trans (Nat.mul_le_mul_right _ hl),
        (verify_eq hx (bitDecode_bitEncode rs)).trans hc⟩
    · rintro ⟨w, _, hv⟩
      cases hd : bitDecode (α := List Row) w with
      | none => simp [verify, hd] at hv
      | some rs => exact sound ((verify_eq hx hd).symm.trans hv)

end MetaMathlibExt.Complexity.NPComplete.PeriodicEventScheduling
