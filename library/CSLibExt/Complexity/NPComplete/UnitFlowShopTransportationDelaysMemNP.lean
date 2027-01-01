/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameDistinct
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.FinRange

/-!
# Unit flow shop with transportation delays belongs to NP

One frame per job gives the two start times `a, b` and an intermediate value `u`.
The verifier checks `a + delay = u` and `u < b < K`. The extra unit in each inequality
accounts for processing time.

The frames double as job identifiers. We reject repeated frames, then compare all ordered
pairs of frames, allowing equal start times only on the diagonal. This works even for
noncanonical encodings: the diagonal test compares raw frames, the time tests compare
numbers. The membership proof runs these checks on the canonical encodings of the decoded
instance and triples. The verifier never iterates up to the binary makespan bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelays

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (Decodable length_bitEncode_list_le length_bitEncode_prod)
open Cslib.Complexity.FramedCNF (length_normalizeNat_le normalizeNat_eq_encode_decode)
open IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Certificate := List (ℕ × ℕ × ℕ)

private def start₁ (p : Bits) := decodeNat (firstFrame p)
private def middle (p : Bits) := decodeNat (firstFrame (afterFrame p))
private def start₂ (p : Bits) := decodeNat (afterFrame (afterFrame p))

private def onTime (k d p : Bits) : Bool :=
  decide (start₁ p + decodeNat d = middle p) &&
    decide (middle p < start₂ p) && decide (start₂ p < decodeNat k)

private def compatible (p q : Bits) : Bool :=
  sameFrame p q || (!decide (start₁ p = start₁ q) && !decide (start₂ p = start₂ q))

private def verify (z : Bits × Bits) : Bool :=
  (bitDecode (α := UnitFlowShopTransportationDelaysInstance) z.1).isSome &&
    all2 onTime (afterFrame z.1) (firstFrame z.1) z.2 &&
    distinctFrames z.2 && allF (fun w p => allF compatible p w) z.2 z.2

/-! ### Polynomial running time -/

private theorem polyOnTime : IsPolyTime fun s => onTime (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hp := polyAfterFrame.comp polyAfterFrame
  have ha := hp.comp polyFirstFrame
  have hd := polyAfterFrame.comp polyFirstFrame
  have hu := (hp.comp polyAfterFrame).comp polyFirstFrame
  have hb := hp.comp hp
  have hs := polyNatEq (polyEncodeAdd ha hd) hu
  simp only [decode_encodeNat] at hs
  exact combine Bool.and (combine Bool.and hs (polyNatLt hu hb)) (polyNatLt hb polyFirstFrame)

private theorem polyCompatible : IsPolyTime fun s => compatible (firstFrame s) (afterFrame s) := by
  have tail₂ := polyAfterFrame.comp polyAfterFrame
  exact combine Bool.or polySameFrame (combine Bool.and (polyNotB (polyNatEq
    (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame)))
      (polyNotB (polyNatEq (polyFirstFrame.comp tail₂) (polyAfterFrame.comp tail₂))))

private theorem checks_verify : DecodedInputTests.Checks
    (fun z : UnitFlowShopTransportationDelaysInstance × Certificate =>
      verify (bitEncode z.1, bitEncode z.2) = true) := by
  obtain ⟨C, hC, he⟩ :=
    Decodable.canon (α := UnitFlowShopTransportationDelaysInstance × Certificate)
  have hx := hC.comp polyFirstFrame
  have hw := hC.comp polyAfterFrame
  have ht := polyAll2 (P := onTime) polyOnTime (hx.comp polyAfterFrame) (hx.comp polyFirstFrame) hw
  have hc := polyAllF (P := fun w p => allF compatible p w)
    (polyAllF (P := compatible) polyCompatible polyAfterFrame polyFirstFrame) hw hw
  refine ⟨_, combine Bool.and (combine Bool.and ht (polyDistinctFrames hw)) hc, ?_⟩
  rintro s ⟨i, c⟩ hs
  simp only [Function.comp_apply, he _ _ hs, PolyRaw.encode_pair, firstFrame_delimit,
    afterFrame_delimit, verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]

/-! ### Interpreting the checks -/

private theorem onTime_iff {x w : Bits} {i : UnitFlowShopTransportationDelaysInstance}
    {ps : List Bits} (hx : bitDecode x = some i) (hw : undelimitBlocks w = some ps) :
    all2 onTime (afterFrame x) (firstFrame x) w = true ↔
      i.1.length = ps.length ∧ ∀ (j : Job i) (hj : j.val < ps.length),
        start₁ ps[j.val] + delay i j = middle ps[j.val] ∧
        middle ps[j.val] < start₂ ps[j.val] ∧ start₂ ps[j.val] < i.2 := by
  obtain ⟨ts, k⟩ := i
  obtain ⟨ht, hk⟩ := decode_pair_fields hx
  rw [decode_list_nat] at ht
  obtain ⟨ds, hds, rfl⟩ := Option.map_eq_some_iff.mp ht
  have he : decodeNat (afterFrame x) = k := Option.some.inj hk
  simp only [all2, hds, hw, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.forall_mem_iff_getElem, List.getElem_zip, onTime,
    he, List.length_map]
  refine and_congr_right fun hl => ?_
  constructor
  · intro h j hj
    have h' := h j.val (by simp [hl, hj])
    simpa [delay, List.get_eq_getElem, and_assoc] using h'
  · intro h j hj
    simp only [List.length_zip, lt_min_iff] at hj
    simpa [delay, List.get_eq_getElem, and_assoc] using h ⟨j, by simpa using hj.1⟩ hj.2

private theorem pairChecks_iff {w : Bits} {n : ℕ} {r : Fin n → Bits}
    (hw : undelimitBlocks w = some (List.ofFn r)) :
    (distinctFrames w = true ∧
      allF (fun v p => allF compatible p v) w w = true) ↔
      Function.Injective (start₁ ∘ r) ∧ Function.Injective (start₂ ∘ r) := by
  rw [distinctFrames_iff hw, List.nodup_ofFn]
  simp only [allF, hw, List.all_eq_true, List.forall_mem_ofFn_iff, compatible, Bool.or_eq_true,
    sameFrame_iff, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨hr, h⟩
    exact ⟨fun {j k} e => hr ((h j k).resolve_right fun hn => hn.1 e),
      fun {j k} e => hr ((h j k).resolve_right fun hn => hn.2 e)⟩
  · rintro ⟨ha, hb⟩
    refine ⟨fun _ _ h => ha (congrArg start₁ h), fun j k => ?_⟩
    by_cases e : j = k
    · exact Or.inl (congrArg r e)
    · exact Or.inr ⟨fun h => e (ha h), fun h => e (hb h)⟩

private theorem sound {x w : Bits} {i : UnitFlowShopTransportationDelaysInstance}
    (hx : bitDecode x = some i) (hv : verify (x, w) = true) :
    UnitFlowShopTransportationDelaysFeasible i := by
  simp only [verify, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨-, ht⟩, hn⟩, hc⟩ := hv
  cases hw : undelimitBlocks w with
  | none => simp [distinctFrames, FrameCount.countCheck, hw] at hn
  | some ps =>
    obtain ⟨hl, htime⟩ := (onTime_iff hx hw).mp ht
    let r : Job i → Bits := fun j => ps[j.val]'(hl ▸ j.isLt)
    have hr : undelimitBlocks w = some (List.ofFn r) := by
      rw [hw, ← List.ofFn_get ps, List.ofFn_congr hl.symm]
      rfl
    obtain ⟨ha, hb⟩ := (pairChecks_iff hr).mp ⟨hn, hc⟩
    refine ⟨![start₁ ∘ r, start₂ ∘ r], ⟨?_, ?_⟩, ?_⟩
    · rw [Fin.forall_fin_two]
      exact ⟨⟨ha, fun _ _ h => h⟩, ⟨hb, fun _ _ h => h⟩⟩
    · intro j
      change start₁ (r j) + 1 + delay i j ≤ start₂ (r j)
      obtain ⟨he, hu, -⟩ := htime j (hl ▸ j.isLt)
      unfold r
      omega
    · exact fun j => (htime j (hl ▸ j.isLt)).2.2

/-! ### Constructing a short certificate -/

private def certificate {i : UnitFlowShopTransportationDelaysInstance} (σ : Fin 2 → Job i → ℕ) :
    Certificate := List.ofFn fun j => (σ 0 j, σ 0 j + delay i j, σ 1 j)

private theorem complete {x : Bits} {i : UnitFlowShopTransportationDelaysInstance}
    (hx : bitDecode x = some i) {σ : Fin 2 → Job i → ℕ}
    (hs : IsUnitFlowShopSchedule (delay i) σ) (hk : ∀ j, σ 1 j + 1 ≤ i.2) :
    verify (x, bitEncode (certificate (i := i) σ)) = true := by
  let row (j : Job i) := bitEncode (σ 0 j, σ 0 j + delay i j, σ 1 j)
  have hw : undelimitBlocks (bitEncode (certificate (i := i) σ)) = some (List.ofFn row) := by
    rw [PolyRaw.encode_list, certificate, List.map_ofFn]
    exact undelimitBlocks_flatten_delimit _
  simp only [verify, hx, Option.isSome_some, Bool.and_eq_true, true_and, and_assoc]
  refine ⟨(onTime_iff hx hw).mpr ⟨List.length_ofFn.symm, ?_⟩, (pairChecks_iff hw).mpr ?_⟩
  · intro j hj
    simp only [List.getElem_ofFn, row, start₁, middle, start₂, PolyRaw.encode_pair,
      BinaryNatEncoding.bitEncode_nat, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
      Fin.eta]
    have h := hs.2 j
    exact ⟨trivial, by omega, hk j⟩
  · simpa [Function.comp_def, start₁, start₂, row, PolyRaw.encode_pair] using
      And.intro (hs.1 0).1 (hs.1 1).1

private theorem certificate_length {x : Bits} {i : UnitFlowShopTransportationDelaysInstance}
    (hx : bitDecode x = some i) {σ : Fin 2 → Job i → ℕ}
    (hs : IsUnitFlowShopSchedule (delay i) σ) (hk : ∀ j, σ 1 j + 1 ≤ i.2) :
    (bitEncode (certificate (i := i) σ)).length ≤ 15 * (x.length + 1) ^ 2 := by
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  have hsize : i.2.size ≤ x.length + 1 := by
    rw [← show decodeNat (afterFrame x) = i.2 from Option.some.inj (decode_pair_fields hx).2,
      ← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
    exact (length_normalizeNat_le _).trans (Nat.succ_le_succ (length_afterFrame_le _))
  refine (length_bitEncode_list_le (m := 5 * (x.length + 1) + 2) ?_).trans ?_
  · intro t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    have h := hs.2 j
    have h' := hk j
    have h₁ := (Nat.size_le_size (show σ 0 j ≤ i.2 by omega)).trans hsize
    have hu := (Nat.size_le_size (show σ 0 j + delay i j ≤ i.2 by omega)).trans hsize
    have h₂ := (Nat.size_le_size (show σ 1 j ≤ i.2 by omega)).trans hsize
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  · rw [certificate, List.length_ofFn]
    nlinarith

/-- **FLOW SHOP WITH TRANSPORTATION DELAYS `F2|p_ij=1;t_i|C_max` belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem unitFlowShopTransportationDelays_mem_NP :
    unitFlowShopTransportationDelaysDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hi := polyDecodable_prod (polyDecodable_list hn) hn
  have hc := polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn hn))
  refine DecodedInputTests.mem_NP_of_checks (good := UnitFlowShopTransportationDelaysFeasible)
    (check := fun i c => verify (bitEncode i, bitEncode c) = true) hi hc
    (Polynomial.C 15 * (Polynomial.X + 1) ^ 2) (fun x => ?_) checks_verify
    (fun i _ h => sound (bitDecode_bitEncode i) h) ?_
  · cases hx : bitDecode (α := UnitFlowShopTransportationDelaysInstance) x <;>
      simp [unitFlowShopTransportationDelaysDec, hx, WellFormed]
  · rintro x i hx ⟨σ, hs, hk⟩
    exact ⟨_, complete (bitDecode_bitEncode i) hs hk, by simpa using certificate_length hx hs hk⟩

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelays
