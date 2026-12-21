/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.FinRange

/-!
# Unit flow shop with transportation delays belongs to NP

One frame per job gives the two start times `a, b` and an intermediate value `u`.
The verifier checks `a + delay = u` by selecting both summands in a SUBSET-SUM instance,
then checks `u < b < K`. The extra unit in each inequality accounts for processing time.

The frames double as job identifiers. We reject repeated frames, then compare all ordered
pairs of frames, allowing equal start times only on the diagonal. This works even for
noncanonical encodings: the diagonal test compares raw frames, the time tests compare
numbers. The three fields are total functions of a frame; only the outer framing needs
to be checked. The verifier never iterates up to the binary makespan bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelays

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameCount StreamScan
open Cslib.Complexity.Karp (encodeSS isPolyTime_ssCheck)
open Cslib.Complexity.Karp.SSVerify (ssCheck ssCheck_encode pick)
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open IsPolyTime (combine)

private abbrev Bits := List Bool

private def start₁ (p : Bits) := decodeNat (firstFrame p)
private def middle (p : Bits) := decodeNat (firstFrame (afterFrame p))
private def start₂ (p : Bits) := decodeNat (afterFrame (afterFrame p))

private def onTime (k d p : Bits) : Bool :=
  ssCheck (encodeSS [start₁ p, decodeNat d] (middle p)) [true, true] &&
    decide (middle p < start₂ p) && decide (start₂ p < decodeNat k)

private def compatible (p q : Bits) : Bool :=
  decide (p = q) || (!decide (start₁ p = start₁ q) && !decide (start₂ p = start₂ q))

private def verify (z : Bits × Bits) : Bool :=
  (bitDecode (α := UnitFlowShopTransportationDelaysInstance) z.1).isSome &&
    all2 onTime (afterFrame z.1) (firstFrame z.1) z.2 &&
    countCheck false z.2 [true, true] && allF (fun w p => allF compatible p w) z.2 z.2

/-! ### Polynomial running time -/

private theorem polyOnTime : IsPolyTime fun s => onTime (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hp := polyAfterFrame.comp polyAfterFrame
  have ha := hp.comp polyFirstFrame
  have hd := polyAfterFrame.comp polyFirstFrame
  have hu := (hp.comp polyAfterFrame).comp polyFirstFrame
  have hb := hp.comp hp
  have norm := NormalizeMachine.isPolyTime_normalizeNat
  have hss := polyPack (hu.comp norm) (polyPack (ha.comp norm) ((hd.comp norm).comp polyDelimit))
  have hsum := (polyPair hss (polyConst [true, true])).comp isPolyTime_ssCheck
  have h := combine Bool.and (combine Bool.and hsum (polyNatLt hu hb))
    (polyNatLt hb polyFirstFrame)
  simpa [onTime, start₁, start₂, middle, Function.comp_def, encodeSS,
    normalizeNat_eq_encode_decode] using! h

-- Both raw frames occur at least twice in the two-frame stream exactly when they agree.
private theorem polyCompatible : IsPolyTime fun s => compatible (firstFrame s) (afterFrame s) := by
  have he : IsPolyTime fun s => decide (firstFrame s = afterFrame s) := by
    have h := (polyPair (polyPack polyFirstFrame (polyAfterFrame.comp polyDelimit))
      (polyConst [true, true])).comp (isPolyTime_countCheck true)
    convert h using 2 with s
    let a := firstFrame s
    let b := afterFrame s
    change decide (a = b) = countCheck true (delimit a ++ delimit b) [true, true]
    have hw := undelimitBlocks_flatten_delimit [a, b]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil] at hw
    rw [countCheck, hw]
    by_cases hab : a = b <;> simp [List.count_cons, hab, Ne.symm]
  have tail₂ := polyAfterFrame.comp polyAfterFrame
  exact combine Bool.or he (combine Bool.and (polyNotB (polyNatEq
    (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame)))
      (polyNotB (polyNatEq (polyFirstFrame.comp tail₂) (polyAfterFrame.comp tail₂))))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hd := polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat _ hx
  have ht := polyAll2 (P := onTime) polyOnTime (hx.comp polyAfterFrame) (hx.comp polyFirstFrame) hw
  have hn := (polyPair hw (polyConst [true, true])).comp (isPolyTime_countCheck false)
  have hc := polyAllF (P := fun w p => allF compatible p w)
    (polyAllF (P := compatible) polyCompatible polyAfterFrame polyFirstFrame) hw hw
  refine polyFromRaw (combine Bool.and (combine Bool.and (combine Bool.and hd ht) hn) hc) ?_
  rintro ⟨x, w⟩
  have hz : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [verify, Function.comp_apply, hz, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode]

/-! ### Interpreting the checks -/

private theorem distinct_iff {w : Bits} {ps : List Bits} (hw : undelimitBlocks w = some ps) :
    countCheck false w [true, true] = true ↔ ps.Nodup := by
  simp only [countCheck, hw, List.all_eq_true, List.length_cons, List.length_nil,
    beq_iff_eq, decide_eq_false_iff_not, List.nodup_iff_count_eq_one]
  exact forall_congr' fun p => forall_congr' fun hp => by
    have := List.count_pos_iff.mpr hp
    omega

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
    List.forall_mem_iff_getElem, List.getElem_zip, onTime, ssCheck_encode, pick,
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
    (countCheck false w [true, true] = true ∧
      allF (fun v p => allF compatible p v) w w = true) ↔
      Function.Injective (start₁ ∘ r) ∧ Function.Injective (start₂ ∘ r) := by
  rw [distinct_iff hw, List.nodup_ofFn]
  simp only [allF, hw, List.all_eq_true, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, compatible, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not]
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
  | none => simp [countCheck, hw] at hn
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

private def row {i : UnitFlowShopTransportationDelaysInstance} (σ : Fin 2 → Job i → ℕ)
    (j : Job i) : Bits :=
  delimit (encodeNat (σ 0 j)) ++
    (delimit (encodeNat (σ 0 j + delay i j)) ++ encodeNat (σ 1 j))

private def certificate {i : UnitFlowShopTransportationDelaysInstance} (σ : Fin 2 → Job i → ℕ) :
    Bits := ((List.ofFn (row (i := i) σ)).map delimit).flatten

private theorem complete {x : Bits} {i : UnitFlowShopTransportationDelaysInstance}
    (hx : bitDecode x = some i) {σ : Fin 2 → Job i → ℕ}
    (hs : IsUnitFlowShopSchedule (delay i) σ) (hk : ∀ j, σ 1 j + 1 ≤ i.2) :
    verify (x, certificate (i := i) σ) = true := by
  have hw := undelimitBlocks_flatten_delimit (List.ofFn (row (i := i) σ))
  simp only [verify, hx, Option.isSome_some, Bool.and_eq_true, true_and, and_assoc]
  refine ⟨(onTime_iff hx hw).mpr ⟨List.length_ofFn.symm, ?_⟩, (pairChecks_iff hw).mpr ?_⟩
  · intro j hj
    simp only [List.getElem_ofFn, row, start₁, middle, start₂, firstFrame_delimit,
      afterFrame_delimit, decode_encodeNat, Fin.eta]
    have h := hs.2 j
    exact ⟨trivial, by omega, hk j⟩
  · simpa [Function.comp_def, start₁, start₂, row] using And.intro (hs.1 0).1 (hs.1 1).1

private theorem certificate_length {x : Bits} {i : UnitFlowShopTransportationDelaysInstance}
    (hx : bitDecode x = some i) {σ : Fin 2 → Job i → ℕ}
    (hs : IsUnitFlowShopSchedule (delay i) σ) (hk : ∀ j, σ 1 j + 1 ≤ i.2) :
    (certificate (i := i) σ).length ≤ 15 * (x.length + 1) ^ 2 := by
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  have hsize : i.2.size ≤ x.length + 1 := by
    obtain ⟨p, q, he, -, hq⟩ := decoded_pair_parts (a := i.1) (b := i.2) hx
    have h : decodeNat q = i.2 := Option.some.inj hq
    have hlen := length_normalizeNat_le q
    rw [normalizeNat_eq_encode_decode, h, BinaryNatEncoding.length_encodeNat] at hlen
    rw [he, List.length_append]
    omega
  have hrow (j : Job i) : (delimit (row (i := i) σ j)).length ≤ 15 * (x.length + 1) := by
    have h := hs.2 j
    have h' := hk j
    have h₁ := (Nat.size_le_size (show σ 0 j ≤ i.2 by omega)).trans hsize
    have hu := (Nat.size_le_size (show σ 0 j + delay i j ≤ i.2 by omega)).trans hsize
    have h₂ := (Nat.size_le_size (show σ 1 j ≤ i.2 by omega)).trans hsize
    simp only [row, length_delimit, List.length_append, BinaryNatEncoding.length_encodeNat]
    omega
  rw [certificate, List.length_flatten]
  refine (List.sum_le_length_nsmul _ (15 * (x.length + 1)) ?_).trans ?_
  · simp only [List.mem_map, List.mem_ofFn]
    rintro _ ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩
    exact hrow j
  · simp only [List.length_map, List.length_ofFn, smul_eq_mul]
    nlinarith

/-- **FLOW SHOP WITH TRANSPORTATION DELAYS `F2|p_ij=1;t_i|C_max` belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem unitFlowShopTransportationDelays_mem_NP :
    unitFlowShopTransportationDelaysDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 15 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := UnitFlowShopTransportationDelaysInstance) x with
  | none => simp [unitFlowShopTransportationDelaysDec, verify, hx]
  | some i =>
    simp only [unitFlowShopTransportationDelaysDec, hx, decide_eq_true_eq, WellFormed, true_and]
    constructor
    · rintro ⟨σ, hs, hk⟩
      exact ⟨_, by simpa using certificate_length hx hs hk, complete hx hs hk⟩
    · rintro ⟨w, -, hv⟩
      exact sound hx hv

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelays
