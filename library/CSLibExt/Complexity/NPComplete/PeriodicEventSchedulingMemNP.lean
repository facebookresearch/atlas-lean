/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PeriodicEventSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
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
open Cslib.Complexity.PolyTimeKit Cslib.Complexity.FramedCNF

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
  obtain ⟨bn, rest, rfl, hn, hrest⟩ := decoded_pair_parts hx
  obtain ⟨bt, ba, rfl, ht, ha⟩ := decoded_pair_parts hrest
  have sn := length_normalizeNat_le bn
  have st := length_normalizeNat_le bt
  simp only [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat,
    Option.some.inj hn, Option.some.inj ht] at sn st
  have := decoded_list_length_le ha
  simp only [List.length_append, length_delimit, ← Nat.size_le]
  refine ⟨by omega, by omega, by omega, fun a h => ?_⟩
  -- Only these two parts of the endpoints can increase the magnitude of a shift.
  let width (a : Arc) := max a.2.2.1.2.size a.2.2.2.1.size
  have hs := sum_le_of_decode width (by
    intro b arc h
    obtain ⟨_, _, rfl, _, h⟩ := decoded_pair_parts h
    obtain ⟨_, _, rfl, _, h⟩ := decoded_pair_parts h
    obtain ⟨_, _, rfl, hl, hu⟩ := decoded_pair_parts h
    obtain ⟨_, l, rfl, _, hl⟩ := decoded_pair_parts hl
    obtain ⟨u, _, rfl, hu, _⟩ := decoded_pair_parts hu
    have sl := length_normalizeNat_le l
    have su := length_normalizeNat_le u
    simp only [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat,
      Option.some.inj hl, Option.some.inj hu] at sl su
    simp only [List.length_append, length_delimit]
    exact max_le (sl.trans (by omega)) (su.trans (by omega))) ha
  have he := (List.le_sum_of_mem (List.mem_map_of_mem (f := width) h)).trans hs
  exact max_le_iff.mp (he.trans (by omega))

private theorem row_length {b : ℕ} {r : Row} (hi : r.1 < 2 ^ b) (ht : r.2.1 < 2 ^ b)
    (hp : r.2.2.1 < 2 ^ (b + 1)) (hm : r.2.2.2 < 2 ^ (b + 1)) :
    (bitEncode r).length ≤ 7 * b + 6 := by
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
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
      simp only [length_bitEncode_cons, List.length_cons]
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

-- Executable form of the decoded check for the bit-string examples.
private def verify (x w : Bits) : Bool :=
  match bitDecode (α := PeriodicEventSchedulingInstance) x, bitDecode (α := List Row) w with
  | some (n, T, as), some rs => check n T as rs
  | _, _ => false

private theorem verify_eq {x w : Bits} {n T : ℕ} {as : List Arc} {rs : List Row}
    (hx : bitDecode x = some (n, T, as)) (hw : bitDecode w = some rs) :
    verify x w = check n T as rs := by
  simp [verify, hx, hw]

open Decoded in
private theorem checkPoly : Test (fun z : PeriodicEventSchedulingInstance × List Row =>
    check z.1.1 z.1.2.1 z.1.2.2 z.2 = true) := by
  have h := Readable.input (Γ := PeriodicEventSchedulingInstance × List Row)
  have n := h.fst.fst
  have t := h.fst.snd.fst
  have arcs := h.fst.snd.snd
  have rs := h.snd
  simp only [check_iff, WellFormed, ne_eq, fits, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  apply Test.and
  · apply Test.and (Test.lt (.const 0) t)
    apply Test.all arcs
    exact (Test.lt Readable.input.snd.fst n.lift).and
      ((Test.lt Readable.input.snd.snd.fst n.lift).and
        (Test.eq Readable.input.snd.fst Readable.input.snd.snd.fst).not)
  apply Test.and
  · apply Test.all rs
    apply Test.and (Test.lt Readable.input.snd.snd.fst t.lift)
    apply Test.all rs.lift
    exact (Test.eq Readable.input.fst.snd.fst Readable.input.snd.fst).imp
      (Test.eq Readable.input.fst.snd.snd.fst Readable.input.snd.snd.fst)
  apply Test.all arcs
  apply Test.ex rs.lift
  apply Test.ex rs.lift.lift
  -- Multiply the period by each of the two shift counts on the source row.
  let Context := (((PeriodicEventSchedulingInstance × List Row) × Arc) × Row) × Row
  have z := Readable.input (Γ := Context)
  have a := z.fst.fst.snd
  have r := z.fst.snd
  have s := z.snd
  have shift {f : Context → ℕ} (hf : Readable f) :
      Readable (fun x => x.1.1.1.1.2.1 * f x) := by
    obtain ⟨_, hT, ht⟩ := z.fst.fst.fst.fst.snd.fst
    obtain ⟨_, hF, hf⟩ := hf
    refine ⟨_, polyEncodeMul hT hF, fun b x hx => ?_⟩
    rw [Option.some.inj (ht b x hx), Option.some.inj (hf b x hx)]
    exact bitDecode_bitEncode _
  have p := s.snd.fst.add (shift r.snd.snd.fst)
  have m := r.snd.fst.add (shift r.snd.snd.snd)
  have lo := a.snd.snd.fst
  have hi := a.snd.snd.snd
  exact (((Test.eq r.fst a.fst).and (Test.eq s.fst a.snd.fst)).and
    (Test.lt (p.add lo.snd) (m.add lo.fst)).not).and (Test.lt (m.add hi.fst) (p.add hi.snd)).not

/-- **PERIODIC EVENT SCHEDULING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem periodicEventScheduling_mem_NP :
    periodicEventSchedulingDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have pair := polyDecodable_prod hn hn
  have arc := polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod pair pair))
  have row := polyDecodable_prod hn (polyDecodable_prod hn pair)
  have inst := polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_list arc))
  open Polynomial in
    refine DecodedInputTests.mem_NP_of_checks
      (good := fun i => WellFormed i ∧ PeriodicEventSchedulingFeasible i)
      (check := fun i rs => check i.1 i.2.1 i.2.2 rs = true) inst (polyDecodable_list row)
      (X * (C 28 * (X + 1) + C 26)) (fun x => ?_) checkPoly (fun _ _ h => sound h)
      (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := PeriodicEventSchedulingInstance) x <;>
      simp [periodicEventSchedulingDec, hx]
  · obtain ⟨n, T, as⟩ := i
    obtain ⟨hl, hn, ht, hb⟩ := input_bounds hx
    obtain ⟨rs, hr, hc⟩ := certificate hn ht hb hg.1 hg.2
    exact ⟨rs, hc, by simpa using hr.trans (Nat.mul_le_mul_right _ hl)⟩

end MetaMathlibExt.Complexity.NPComplete.PeriodicEventScheduling
