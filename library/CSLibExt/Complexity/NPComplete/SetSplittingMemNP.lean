/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SetSplittingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.NPComplete.KFacilityLocationMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# SET SPLITTING belongs to NP

This module proves `setSplitting_mem_NP`: SET SPLITTING belongs to `Cslib.Complexity.NP`, with a
certificate listing one side of the split.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SetSplitting

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open ClosureCertificatesRaw (natMemRaw natMemRaw_eq polyNatMemRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)

-- The context is the framed universe size followed by the certificate.
private def splitRow (ctx r : List Bool) : Bool :=
  (BanksWinner.nodupRaw true r &&
    allF (fun n a => decide (decodeNat a < decodeNat n)) (firstFrame ctx) r) &&
  (anyF natMemRaw (afterFrame ctx) r && anyF (fun w a => !natMemRaw w a) (afterFrame ctx) r)

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := SetSplittingInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) q.2).isSome &&
    allF splitRow (delimit (firstFrame q.1) ++ q.2) (afterFrame q.1)

private theorem verify_iff {x w : List Bool} {i : SetSplittingInstance} {t : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some t) :
    verify (x, w) = true ↔ WellFormed i ∧
      ∀ s ∈ i.2, (∃ a ∈ s, a ∈ t) ∧ ∃ b ∈ s, b ∉ t := by
  obtain ⟨n, rows⟩ := i
  obtain ⟨hn, hrows⟩ := decode_pair_fields hx
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and]
  rw [allF_decode hrows (Q := fun s =>
    (decide s.Nodup && s.all fun a => decide (a < n)) &&
    (s.any t.contains && s.any fun a => !t.contains a))]
  · simp only [WellFormed, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem,
      forall_and]
  · intro r s hr
    rw [splitRow, firstFrame_delimit, afterFrame_delimit, BanksWinner.nodupRaw_nat hr]
    congr 1
    · congr 1
      exact allF_decode hr fun a v ha => by rw [Option.some.inj ha, Option.some.inj hn]
    · congr 1 <;> exact anyF_decode hr fun a v ha => by rw [natMemRaw_eq hw, Option.some.inj ha]

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have bounds := polyAllF (P := fun n b => decide (decodeNat b < decodeNat n))
    (polyNatLt a f) (f.comp f) a
  have mem := polyNatMemRaw f a
  have hit := polyAnyF (P := natMemRaw) mem (f.comp a) a
  have miss := polyAnyF (P := fun w b => !natMemRaw w b) (polyNotB mem) (f.comp a) a
  have row : IsPolyTime fun s => splitRow (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (BanksWinner.polyNodupRaw true a) bounds)
      (combine Bool.and hit miss)
  have unpack : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp unpack
  have w := a.comp unpack
  have list := polyDecodable_list polyDecodable_nat
  have inst := polyDecodable_prod polyDecodable_nat (polyDecodable_list list)
  have valid := combine Bool.and (inst _ x) (list _ w)
  have rows := polyAllF row (polyPack (x.comp f) w) (x.comp a)
  refine polyFromRaw (combine Bool.and valid rows) fun ⟨p, t⟩ => ?_
  have pair : bitEncode (p, t) = delimit (bitEncode p) ++ bitEncode t := rfl
  simp only [pair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

-- The value of n can be exponential in the input length. Only entries of the given rows are
-- needed, even counting every occurrence of the same entry in different rows.
private theorem certificate_bound {x : List Bool} {i : SetSplittingInstance}
    (hx : bitDecode x = some i) (S : Finset ℕ) :
    (bitEncode (i.2.flatten.filter fun a => decide (a ∈ S))).length ≤
      x.length * (2 * (x.length + 1) + 1) := by
  obtain ⟨n, rows⟩ := i
  have hr := (decode_pair_fields hx).2
  have hlen : rows.flatten.length ≤ x.length := by
    rw [List.length_flatten]
    exact (sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hr).trans
      (length_afterFrame_le x)
  refine (list_nat_encode_length_le _ (x.length + 1) ?_).trans
    (Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans hlen))
  intro a ha
  obtain ⟨s, hs, has⟩ := List.mem_flatten.mp (List.mem_filter.mp ha).1
  exact (KFacilityLocation.size_entry_le hr hs has).trans
    (Nat.succ_le_succ (length_afterFrame_le x))

/-- **SET SPLITTING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem setSplitting_mem_NP :
    setSplittingDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X * (Polynomial.C 2 * (Polynomial.X + 1) + 1), verify, polyVerify,
    fun x => ?_⟩
  cases hx : bitDecode (α := SetSplittingInstance) x with
  | none => simp [setSplittingDec, hx, verify]
  | some i =>
    simp only [setSplittingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hwell, S, -, hsplit⟩
      let t := i.2.flatten.filter fun a => decide (a ∈ S)
      refine ⟨bitEncode t, by simpa [t] using certificate_bound hx S,
        (verify_iff hx (bitDecode_bitEncode t)).mpr ⟨hwell, ?_⟩⟩
      intro s hs
      obtain ⟨⟨a, ha, haS⟩, b, hb, hbS⟩ := hsplit s hs
      exact ⟨⟨a, ha, List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨s, hs, ha⟩, decide_eq_true haS⟩⟩,
        b, hb, fun h => hbS (of_decide_eq_true (List.mem_filter.mp h).2)⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verify, hw] at hv
      | some t =>
        obtain ⟨hwell, hsplit⟩ := (verify_iff hx hw).mp hv
        refine ⟨hwell, t.toFinset.filter (· < i.1), fun _ h => (Finset.mem_filter.mp h).2, ?_⟩
        intro s hs
        obtain ⟨⟨a, ha, hat⟩, b, hb, hbt⟩ := hsplit s hs
        exact ⟨⟨a, ha, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hat, (hwell s hs).2 a ha⟩⟩,
          b, hb, fun h => hbt (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)⟩

end MetaMathlibExt.Complexity.NPComplete.SetSplitting
