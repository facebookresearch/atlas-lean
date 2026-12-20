/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnrelatedMachinesMakespanTwoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.OfFn

/-!
# NP membership for unrelated parallel machines with makespan two

The certificate gives a distinct pair `(machine, slot)` to each job in input order. There are
only two slots per machine. A job of duration two may use either label, but must be alone on its
machine. Thus the verifier can check the capacity constraint without summing binary numbers or
enumerating the machines. The latter matters when there are no jobs.

The multiplicity test compares raw frames, so the verifier requires canonical binary numbers in
the certificate only. It accepts all decodable representations of a yes-instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnrelatedMachinesMakespanTwo

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Certificate := List (ℕ × ℕ)

private def fits (c : Certificate) (row : List ℕ) (p : ℕ × ℕ) : Bool :=
  decide (p.1 < row.length) && decide (p.2 < 2) && decide (row.getD p.1 0 < 3) &&
    (decide (row.getD p.1 0 < 2) || c.all fun q => !decide (q.1 = p.1) || decide (q.2 = p.2))

private theorem fits_iff {c : Certificate} {row : List ℕ} {p : ℕ × ℕ} :
    fits c row p = true ↔ p.1 < row.length ∧ p.2 < 2 ∧ row.getD p.1 0 < 3 ∧
      (row.getD p.1 0 < 2 ∨ ∀ q ∈ c, q.1 = p.1 → q.2 = p.2) := by
  simp [fits, and_assoc, imp_iff_not_or]

private theorem sound {i : UnrelatedMachinesMakespanTwoInstance} (hw : WellFormed i)
    {c : Certificate} (hd : c.Nodup) (hc : List.Forall₂ (fun r p => fits c r p = true) i.2 c) :
    UnrelatedMachinesMakespanTwoFeasible i := by
  let entry (j : Job i) := c.get (j.cast hc.length_eq)
  have he (j : Job i) := fits_iff.mp (show fits c (i.2.get j) (entry j) = true from
    hc.get j.isLt (j.cast hc.length_eq).isLt)
  have hi : Function.Injective entry := by
    intro a b h
    have hv := congrArg Fin.val (hd.get_inj_iff.mp h)
    exact Fin.ext hv
  let σ : Job i → Machine i := fun j => ⟨(entry j).1,
    (he j).1.trans_eq (hw.2 _ (List.get_mem _ j)).1⟩
  refine ⟨σ, fun k => ?_⟩
  let s := Finset.univ.filter (fun j => σ j = k)
  have hk (j) (hj : j ∈ s) : (entry j).1 = k.val :=
    congrArg Fin.val (Finset.mem_filter.mp hj).2
  by_cases h : ∀ j ∈ s, processingTime i j k < 2
  · have hcard : s.card ≤ (Finset.range 2).card := by
      refine Finset.card_le_card_of_injOn (fun j => (entry j).2)
        (fun j _ => Finset.mem_range.mpr (he j).2.1) ?_
      exact fun a ha b hb hab => hi (Prod.ext ((hk a ha).trans (hk b hb).symm) hab)
    calc ∑ j ∈ s, processingTime i j k ≤ ∑ _j ∈ s, (1 : ℕ) :=
          Finset.sum_le_sum fun j hj => Nat.le_of_lt_succ (h j hj)
      _ ≤ 2 := by simpa using hcard
  · push Not at h
    obtain ⟨j, hj, ht⟩ := h
    obtain ⟨-, -, h3, h2⟩ := he j
    rw [hk j hj] at h3 h2
    have alone := h2.resolve_left (Nat.not_lt.mpr ht)
    have hs : s = {j} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hj, fun a ha =>
      hi (Prod.ext ((hk a ha).trans (hk j hj).symm) (alone (entry a) (List.get_mem _ _) (hk a ha)))⟩
    change ∑ a ∈ s, processingTime i a k ≤ 2
    rw [hs, Finset.sum_singleton]
    exact Nat.le_of_lt_succ h3

private theorem complete {i : UnrelatedMachinesMakespanTwoInstance} (hw : WellFormed i)
    (hf : UnrelatedMachinesMakespanTwoFeasible i) :
    ∃ c : Certificate, c.Nodup ∧ List.Forall₂ (fun r p => fits c r p = true) i.2 c := by
  obtain ⟨σ, hσ⟩ := hf
  let jobs (k : Machine i) := Finset.univ.filter fun j => σ j = k
  have mem (j : Job i) : j ∈ jobs (σ j) := by simp [jobs]
  have pos (j : Job i) (k : Machine i) : 0 < processingTime i j k := by
    obtain ⟨hl, hp⟩ := hw.2 _ (i.2.get_mem j)
    have hk := k.isLt.trans_eq hl.symm
    rw [processingTime, List.getD_eq_getElem _ _ hk]
    exact hp _ (List.getElem_mem hk)
  have slots (k : Machine i) : ∃ f : Job i → Fin 2, Set.InjOn f ↑(jobs k) := by
    have bound : (jobs k).card ≤ 2 := by
      calc (jobs k).card = ∑ _j ∈ jobs k, (1 : ℕ) := by simp
        _ ≤ ∑ j ∈ jobs k, processingTime i j k := Finset.sum_le_sum fun j _ => pos j k
        _ ≤ 2 := hσ k
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := ↥(jobs k)) (β := Fin 2) (by simpa using bound)
    refine ⟨fun j => if hj : j ∈ jobs k then e ⟨j, hj⟩ else 0, ?_⟩
    intro a ha b hb hab
    simp only [dite_eq_left (show a ∈ jobs k from ha),
      dite_eq_left (show b ∈ jobs k from hb)] at hab
    exact congrArg Subtype.val (e.injective hab)
  choose slot inj using slots
  let entry (j : Job i) : ℕ × ℕ := ((σ j).val, (slot (σ j) j).val)
  have hi : Function.Injective entry := by
    intro a b h
    have hk : σ a = σ b := Fin.ext (congrArg Prod.fst h)
    have hs : slot (σ a) a = slot (σ b) b := Fin.ext (congrArg Prod.snd h)
    rw [hk] at hs
    exact inj (σ b) (by rw [← hk]; exact mem a) (mem b) hs
  refine ⟨List.ofFn entry, List.nodup_ofFn.mpr hi, List.forall₂_of_length_eq_of_get
    List.length_ofFn.symm ?_⟩
  intro n hn hn'
  let j : Job i := ⟨n, hn⟩
  rw [List.get_ofFn, fits_iff]
  change (σ j).val < (i.2.get j).length ∧ (slot (σ j) j).val < 2 ∧
    processingTime i j (σ j) < 3 ∧ (processingTime i j (σ j) < 2 ∨ _)
  have ht := (Finset.single_le_sum (f := fun a => processingTime i a (σ j))
    (fun _ _ => Nat.zero_le _) (mem j)).trans (hσ _)
  refine ⟨(σ j).isLt.trans_eq (hw.2 _ (i.2.get_mem j)).1.symm, (slot _ j).isLt,
    Nat.lt_succ_of_le ht, or_iff_not_imp_left.mpr ?_⟩
  intro h2 q hq hqk
  obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hq
  have ha : σ a = σ j := Fin.ext hqk
  suffices a = j by subst a; rfl
  by_contra hne
  have sub : {a, j} ⊆ jobs (σ j) := Finset.insert_subset (by rw [← ha]; exact mem a)
    (Finset.singleton_subset_iff.mpr (mem j))
  have hsum := (Finset.sum_le_sum_of_subset (f := fun b => processingTime i b (σ j)) sub).trans
    (hσ (σ j))
  rw [Finset.sum_pair hne] at hsum
  have := pos a (σ j)
  omega

/-! ### Distinctness of the entries -/

-- Only the certificate must use canonical codes. A nonempty canonical number ends in `true`.
private def canonical (b : List Bool) : Bool := decide (b.getLast? ≠ some false)

private theorem canonical_iff (p : List Bool) :
    canonical p = true ↔ p = bitEncode (decodeNat p) := by
  rw [canonical, decide_eq_true_eq, BinaryNatEncoding.bitEncode_nat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    Cslib.Complexity.FramedCNF.normalizeNat]
  split <;> simp_all

private theorem polyCanonical : IsPolyTime canonical := by
  let last := blocks [] (fun _ => []) (fun b => [decide (b ≠ some false)])
  have h : IsPolyTime last := polyBlocks _ _ _
  have he : canonical = fun p => (last (delimit p)).headD false := by
    funext p
    unfold last
    rw [← List.append_nil (delimit p), blocks_frame,
      List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)]
    simp [canonical]
  rw [he]
  exact polyHead (polyDelimit.comp h)

private def canonicalPair (_c p : List Bool) : Bool :=
  canonical (firstFrame p) && canonical (afterFrame p)

private theorem canonical_cert {w : List Bool} {c : Certificate} (hw : bitDecode w = some c) :
    allF canonicalPair [] w = true ↔ w = bitEncode c := by
  constructor
  · change (undelimitBlocks w).bind (List.mapM bitDecode) = some c at hw
    obtain ⟨ps, hp, hc⟩ := Option.bind_eq_some_iff.mp hw
    simp only [allF, hp, List.all_eq_true]
    intro h
    suffices ps = c.map bitEncode by rw [blocks_decode_sound hp, this]; rfl
    have hf := List.mapM_eq_some_iff_forall₂.mp hc
    clear hp hw hc
    induction hf with
    | nil => rfl
    | @cons p a ps cs ha _ ih =>
      obtain ⟨u, v, rfl, hu, hv⟩ := decoded_pair_parts ha
      have hpair := h _ List.mem_cons_self
      simp only [canonicalPair, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
        canonical_iff, Option.some.inj hu, Option.some.inj hv] at hpair
      rw [List.map_cons, ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), hpair.1, hpair.2]
      rfl
  · rintro rfl
    change allF canonicalPair [] ((c.map bitEncode).map delimit).flatten = true
    simp only [allF, undelimitBlocks_flatten_delimit, List.all_eq_true, List.mem_map]
    rintro _ ⟨⟨m, t⟩, _, rfl⟩
    change canonicalPair [] (delimit (encodeNat m) ++ encodeNat t) = true
    simp [canonicalPair, canonical_iff, BinaryNatEncoding.bitEncode_nat]

private theorem distinct_iff (c : Certificate) :
    FrameCount.countCheck false (bitEncode c) [true, true] = true ↔ c.Nodup := by
  have hinj : Function.Injective (bitEncode (α := ℕ × ℕ)) :=
    Function.LeftInverse.injective (g := fun p => (bitDecode p).getD (0, 0))
      (by simp [Function.LeftInverse])
  change FrameCount.countCheck false ((c.map bitEncode).map delimit).flatten _ = _ ↔ _
  rw [FrameCount.countCheck, undelimitBlocks_flatten_delimit, ← List.nodup_map_iff hinj,
    List.nodup_iff_count_le_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil, not_le]
  exact ⟨fun h p => by
    by_cases hp : p ∈ c.map bitEncode
    · exact Nat.le_of_lt_succ (h p hp)
    · simp [List.count_eq_zero_of_not_mem hp], fun h p _ => Nat.lt_succ_of_le (h p)⟩

/-! ### Reading the instance and certificate together -/

private def compatible (p q : List Bool) : Bool :=
  !decide (decodeNat (firstFrame q) = decodeNat (firstFrame p)) ||
    decide (decodeNat (afterFrame q) = decodeNat (afterFrame p))

private def fitsRaw (w row p : List Bool) : Bool :=
  let duration := decodeNat (frameAt (firstFrame p) row)
  frameLt (firstFrame p) row && decide (decodeNat (afterFrame p) < 2) &&
    decide (duration < 3) && (decide (duration < 2) || allF compatible p w)

private def rowRaw (m r : List Bool) : Bool :=
  frameCountEq m r && allF (fun _ b => !b.isEmpty) [] r

private def verify (q : List Bool × List Bool) : Bool :=
  let x := q.1
  let w := q.2
  (bitDecode (α := UnrelatedMachinesMakespanTwoInstance) x).isSome &&
    (bitDecode (α := Certificate) w).isSome && allF canonicalPair [] w &&
    FrameCount.countCheck false w [true, true] && !(firstFrame x).isEmpty &&
    allF rowRaw (firstFrame x) (afterFrame x) && all2 fitsRaw w (afterFrame x) w

private theorem fitsRaw_eq {w r p : List Bool} {c : Certificate} {row : List ℕ} {a : ℕ × ℕ}
    (hw : bitDecode w = some c) (hr : bitDecode r = some row) (hp : bitDecode p = some a) :
    fitsRaw w r p = fits c row a := by
  obtain ⟨hm, ht⟩ := decode_pair_fields hp
  have em : decodeNat (firstFrame p) = a.1 := Option.some.inj hm
  have et : decodeNat (afterFrame p) = a.2 := Option.some.inj ht
  simp only [fitsRaw, fits, frameLt_decode hr, em, et]
  by_cases h : a.1 < row.length
  · have hd := frameAt_decode hr (j := firstFrame p) (by rwa [em])
    simp only [em] at hd
    have ed : decodeNat (frameAt (firstFrame p) r) = row[a.1] := Option.some.inj hd
    rw [ed, List.getD_eq_getElem _ _ h]
    rw [allF_decode hw]
    intro q b hq
    obtain ⟨hu, hv⟩ := decode_pair_fields hq
    rw [compatible, em, et, Option.some.inj hu, Option.some.inj hv]
  · simp [h]

private theorem verify_iff {x w : List Bool} {i : UnrelatedMachinesMakespanTwoInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = true ↔ w = bitEncode c ∧ c.Nodup ∧ WellFormed i ∧
      List.Forall₂ (fun r p => fits c r p = true) i.2 c := by
  obtain ⟨hm, hr⟩ := decode_pair_fields hx
  have em : decodeNat (firstFrame x) = i.1 := Option.some.inj hm
  have hpos (b : List Bool) : (!b.isEmpty) = true ↔ 0 < decodeNat b := by
    simp [Nat.pos_iff_ne_zero, decodeNat_eq_zero_iff]
  have hrows : allF rowRaw (firstFrame x) (afterFrame x) = true ↔
      ∀ r ∈ i.2, r.length = i.1 ∧ ∀ p ∈ r, 0 < p := by
    rw [allF_decode (Q := fun r => decide (r.length = i.1) && r.all fun p => decide (0 < p)) hr]
    · simp [List.all_eq_true]
    intro b r hb
    rw [rowRaw, frameCountEq_decode hb, em, allF_decode hb]
    intro p a ha
    rw [Bool.eq_iff_iff, hpos, Option.some.inj ha, decide_eq_true_eq]
  simp only [verify, hx, hw, Option.isSome_some, Bool.and_eq_true, true_and, and_assoc,
    canonical_cert hw, hrows, WellFormed, hpos, em,
    all2_decode (Q := fits c) hr hw (fun _ _ _ _ h₁ h₂ => fitsRaw_eq hw h₁ h₂),
    decide_eq_true_eq, List.all_eq_true, List.forall₂_iff_zip]
  refine and_congr_right fun he => ?_
  rw [he, distinct_iff]
  simp only [Prod.forall]

/-! ### Complexity bounds -/

private theorem polyFits : IsPolyTime fun s =>
    fitsRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hcompat : IsPolyTime fun s => compatible (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq (polyAfterFrame.comp polyFirstFrame)
      (polyFirstFrame.comp polyFirstFrame)))
      (polyNatEq (polyAfterFrame.comp polyAfterFrame) (polyFirstFrame.comp polyAfterFrame))
  have hrow := polyAfterFrame.comp polyFirstFrame
  have hp := polyAfterFrame.comp polyAfterFrame
  have hm := hp.comp polyFirstFrame
  have hd := polyFrameAt hm hrow
  have htwo := polyConst [false, true]
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyFrameLt hm hrow)
    (polyNatLt (hp.comp polyAfterFrame) htwo)) (polyNatLt hd (polyConst [true, true])))
    (combine Bool.or (polyNatLt hd htwo) (polyAllF hcompat hp polyFirstFrame))

private theorem polyVerify : IsPolyTime verify := by
  have unpack : IsPolyTime unframeBits := polyBlocks _ _ _
  have input := polyFirstFrame.comp unpack
  have cert := polyAfterFrame.comp unpack
  have rows := input.comp polyAfterFrame
  have m := input.comp polyFirstFrame
  have hi := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_list polyDecodable_nat)) _ input
  have hc := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat) _ cert
  have codes := polyAllF (P := canonicalPair) (combine Bool.and
    ((polyAfterFrame.comp polyFirstFrame).comp polyCanonical)
    ((polyAfterFrame.comp polyAfterFrame).comp polyCanonical)) (polyConst []) cert
  have unique := (polyPair cert (polyConst [true, true])).comp
    (FrameCount.isPolyTime_countCheck false)
  have hrow : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameCountEq polyFirstFrame polyAfterFrame)
      (polyAllF (P := fun _ b => !b.isEmpty) (polyNotB (polyAfterFrame.comp polyIsEmpty))
        (polyConst []) polyAfterFrame)
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and hi hc) codes) unique) (polyNotB (m.comp polyIsEmpty)))
    (polyAllF hrow m rows)) (polyAll2 polyFits cert rows cert)
  apply polyFromRaw h
  rintro ⟨x, w⟩
  have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [Function.comp_apply, enc, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

-- Bound each machine label by the length of its own row, not by the value of the binary
-- machine count. The bound therefore also works for an instance without rows.
private theorem short {x : List Bool} {i : UnrelatedMachinesMakespanTwoInstance}
    (hx : bitDecode x = some i) {c : Certificate}
    (hc : List.Forall₂ (fun r p => fits c r p = true) i.2 c) :
    (bitEncode c).length ≤ 9 * (x.length + 1) ^ 2 := by
  have hn : i.2.length ≤ x.length := decoded_snd_list_length_le hx
  have hs := sum_le_of_decode (α := List ℕ) List.length
    (fun _ _ h => decoded_list_length_le h) (decode_pair_fields hx).2
  have hrows := hs.trans (length_afterFrame_le x)
  have bound : ∀ p ∈ c, p.1 < x.length + 2 ∧ p.2 < x.length + 2 := by
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
    have hj : j.val < i.2.length := j.isLt.trans_eq hc.length_eq.symm
    obtain ⟨hm, ht, -⟩ := fits_iff.mp (hc.get hj j.isLt)
    have hl : (i.2.get ⟨j.val, hj⟩).length ≤ x.length :=
      (List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.mem_map_of_mem (i.2.get_mem ⟨j.val, hj⟩))).trans hrows
    exact ⟨lt_of_lt_of_le hm (by omega), lt_of_lt_of_le ht (by omega)⟩
  calc (bitEncode c).length ≤ c.length * (6 * (x.length + 2) + 3) :=
        GraphColoring.Verification.witness_length_le _ _ bound
    _ ≤ x.length * (6 * (x.length + 2) + 3) :=
        Nat.mul_le_mul_right _ (hc.length_eq.symm.le.trans hn)
    _ ≤ 9 * (x.length + 1) ^ 2 := by nlinarith

/-- **UNRELATED PARALLEL MACHINES WITH MAKESPAN 2 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem unrelatedMachinesMakespanTwo_mem_NP :
    unrelatedMachinesMakespanTwoDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 9 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := UnrelatedMachinesMakespanTwoInstance) x with
  | none => simp [unrelatedMachinesMakespanTwoDec, verify, hx]
  | some i =>
    simp only [unrelatedMachinesMakespanTwoDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hd, hc⟩ := complete hw hf
      exact ⟨bitEncode c, by simpa using short hx hc,
        (verify_iff hx (bitDecode_bitEncode c)).mpr ⟨rfl, hd, hw, hc⟩⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        obtain ⟨-, hd, hi, hc⟩ := (verify_iff hx hw).mp hv
        exact ⟨hi, sound hi hd hc⟩

end MetaMathlibExt.Complexity.NPComplete.UnrelatedMachinesMakespanTwo
