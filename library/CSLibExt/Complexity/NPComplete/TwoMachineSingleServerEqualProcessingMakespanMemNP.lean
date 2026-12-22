/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineSingleServerEqualProcessingMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Order.Interval.Set.Disjoint

/-!
# A certificate for two machines with one setup server and equal processing times

One frame per job gives a positive tag, three times (start, end of setup and completion),
and a machine bit. The verifier checks the two endpoints against the input with two masks on
one three-term sum. A shifted copy of the certificate checks that tags increase strictly, so
the double loop can skip exactly the diagonal even when jobs have identical setup times.
The disjointness test allows an empty setup to lie inside another setup.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerEqualProcessingMakespan

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp (encodeSS isPolyTime_ssCheck)
open Cslib.Complexity.Karp.SSVerify (ssCheck ssCheck_encode pick)
open Cslib.Complexity.FramedCNF NormalizeMachine
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open IsPolyTime (combine)

private abbrev Bits := List Bool

-- Projections are total: even a noncanonical row specifies three times and one machine.
private def tag (r : Bits) := decodeNat (firstFrame r)
private def start (r : Bits) := firstFrame (afterFrame r)
private def loaded (r : Bits) := firstFrame (afterFrame (afterFrame r))
private def finish (r : Bits) := firstFrame (afterFrame (afterFrame (afterFrame r)))
private def side (r : Bits) := (afterFrame (afterFrame (afterFrame (afterFrame r)))).headD false
private def machine (r : Bits) : Fin 2 := if side r then 1 else 0

private def endpoint (full : Bool) (t s p e : Bits) : Bool :=
  ssCheck (encodeSS [decodeNat t, decodeNat s, decodeNat p] (decodeNat e)) [true, true, full]

private def job (x s r : Bits) : Bool :=
  decide (0 < tag r) && endpoint false (start r) s (firstFrame x) (loaded r) &&
    endpoint true (start r) s (firstFrame x) (finish r) &&
    !decide (decodeNat (afterFrame (afterFrame x)) < decodeNat (finish r))

private def apart (a b c d : Bits) : Bool :=
  !(decide (decodeNat a < decodeNat b) && decide (decodeNat c < decodeNat d) &&
    decide (decodeNat a < decodeNat d) && decide (decodeNat c < decodeNat b))

private def compatible (r q : Bits) : Bool :=
  decide (tag r = tag q) || (apart (start r) (loaded r) (start q) (loaded q) &&
    (side r != side q || apart (start r) (finish r) (start q) (finish q)))

-- Tag zero is reserved for the padding frame at either end of the shifted comparison.
private def follows (_ : Bits) (r q : Bits) := decide (tag q = 0) || decide (tag r < tag q)

private def verify (z : Bits × Bits) : Bool :=
  let (x, w) := z
  (bitDecode (α := TwoMachineSingleServerEqualProcessingMakespanInstance) x).isSome &&
    decide (0 < decodeNat (firstFrame x)) && all2 job x (firstFrame (afterFrame x)) w &&
    all2 follows [] (delimit [] ++ w) (w ++ delimit []) &&
    allF (fun ws r => allF compatible r ws) w w

/-! ### Polynomial time on arbitrary bitstrings -/

private theorem polyEndpoint (full : Bool) {t s p e : Bits → Bits}
    (ht : IsPolyTime t) (hs : IsPolyTime s) (hp : IsPolyTime p) (he : IsPolyTime e) :
    IsPolyTime fun x => endpoint full (t x) (s x) (p x) (e x) := by
  have hn := isPolyTime_normalizeNat
  have h := polyPack (he.comp hn) (polyPack (ht.comp hn)
    (polyPack (hs.comp hn) (polyPack (hp.comp hn) (polyConst []))))
  simp only [Function.comp_def, normalizeNat_eq_encode_decode] at h
  exact (polyPair h (polyConst [true, true, full])).comp isPolyTime_ssCheck

private theorem polyJob : IsPolyTime fun z =>
    job (firstFrame z) (firstFrame (afterFrame z)) (afterFrame (afterFrame z)) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hr := ha.comp ha
  have ht := (hr.comp ha).comp hf
  have hu := ((hr.comp ha).comp ha).comp hf
  have hv := (((hr.comp ha).comp ha).comp ha).comp hf
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatLt (polyConst []) (hr.comp hf))
    (polyEndpoint false ht (ha.comp hf) (hf.comp hf) hu))
    (polyEndpoint true ht (ha.comp hf) (hf.comp hf) hv))
    (polyNotB (polyNatLt ((hf.comp ha).comp ha) hv))

private theorem polyApart {a b c d : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) (hd : IsPolyTime d) : IsPolyTime fun z => apart (a z) (b z) (c z) (d z) :=
  polyNotB (combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt ha hb)
    (polyNatLt hc hd)) (polyNatLt ha hd)) (polyNatLt hc hb))

private theorem polyCompatible : IsPolyTime fun z => compatible (firstFrame z) (afterFrame z) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hr := hf.comp ha
  have hq := ha.comp ha
  have hs := (hr.comp ha).comp ha
  have hk := (hq.comp ha).comp ha
  exact combine Bool.or (polyNatEq (hf.comp hf) (ha.comp hf)) (combine Bool.and
    (polyApart (hr.comp hf) ((hr.comp ha).comp hf) (hq.comp hf) ((hq.comp ha).comp hf))
    (combine Bool.or (combine (· != ·) (polyHead (hs.comp ha)) (polyHead (hk.comp ha)))
      (polyApart (hr.comp hf) (hs.comp hf) (hq.comp hf) (hk.comp hf))))

private theorem polyVerify : IsPolyTime verify := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hbits : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := hf.comp hbits
  have hw := ha.comp hbits
  have hd := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)
  have hstep : IsPolyTime fun z =>
      follows (firstFrame z) (firstFrame (afterFrame z)) (afterFrame (afterFrame z)) :=
    combine Bool.or (polyNatEq ((ha.comp ha).comp hf) (polyConst []))
      (polyNatLt ((ha.comp hf).comp hf) ((ha.comp ha).comp hf))
  have hrows := polyAll2 polyJob hx ((hx.comp ha).comp hf) hw
  have htags := polyAll2 hstep (polyConst []) (polyPack (polyConst []) hw)
    (polyAppend hw (polyConst (delimit [])))
  have hpairs := polyAllF (P := fun ws r => allF compatible r ws)
    (polyAllF polyCompatible ha hf) hw hw
  refine polyFromRaw (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (hd _ hx) (polyNatLt (polyConst []) (hx.comp hf))) hrows) htags) hpairs) ?_
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]
  rfl

/-! ### Meaning of the checks -/

private theorem apart_iff (a b c d : Bits) : apart a b c d = true ↔
    Disjoint (Finset.Ico (decodeNat a) (decodeNat b)) (Finset.Ico (decodeNat c) (decodeNat d)) := by
  rw [← Finset.disjoint_coe, Finset.coe_Ico, Finset.coe_Ico, Set.Ico_disjoint_Ico]
  simp [apart]
  omega

private theorem compatible_iff (r q : Bits) : compatible r q = true ↔ (tag r ≠ tag q →
    Disjoint (Finset.Ico (decodeNat (start r)) (decodeNat (loaded r)))
      (Finset.Ico (decodeNat (start q)) (decodeNat (loaded q))) ∧
    (machine r = machine q → Disjoint (Finset.Ico (decodeNat (start r)) (decodeNat (finish r)))
      (Finset.Ico (decodeNat (start q)) (decodeNat (finish q))))) := by
  simp only [compatible, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, apart_iff, machine]
  cases side r <;> cases side q <;> simp <;> tauto

private def Matches (p k s : ℕ) (r : Bits) : Prop :=
  0 < tag r ∧ decodeNat (start r) + s = decodeNat (loaded r) ∧
    decodeNat (start r) + s + p = decodeNat (finish r) ∧ decodeNat (finish r) ≤ k

private theorem job_iff {x : Bits} {p k : ℕ} (hp : decodeNat (firstFrame x) = p)
    (hk : decodeNat (afterFrame (afterFrame x)) = k) (s r : Bits) :
    job x s r = true ↔ Matches p k (decodeNat s) r := by
  simp [Matches, job, endpoint, ssCheck_encode, pick, hp, hk, and_assoc, Nat.add_assoc]

private theorem shifted_iff (a : Bits) (rs : List Bits) (h : ∀ r ∈ rs, 0 < tag r) :
    List.Forall₂ (fun r q => follows [] r q = true) (a :: rs) (rs ++ [[]]) ↔
      (a :: rs).IsChain (fun r q => tag r < tag q) := by
  induction rs generalizing a with
  | nil => simp [follows, show tag [] = 0 from rfl]
  | cons r rs ih =>
    rw [List.cons_append, List.forall₂_cons, List.isChain_cons_cons,
      ih r (fun q hq => h q (by simp [hq]))]
    simp [follows, (h r List.mem_cons_self).ne']

private theorem verify_iff {x w : Bits} {i : TwoMachineSingleServerEqualProcessingMakespanInstance}
    (hx : bitDecode x = some i) {rs : List Bits} (hw : undelimitBlocks w = some rs) :
    verify (x, w) = true ↔ WellFormed i ∧ List.Forall₂ (Matches i.1 i.2.2) i.2.1 rs ∧
      rs.Pairwise (fun r q => tag r < tag q) ∧ ∀ r ∈ rs, ∀ q ∈ rs, compatible r q = true := by
  obtain ⟨p, ss, k⟩ := i
  obtain ⟨hp, hr⟩ := decode_pair_fields hx
  obtain ⟨hs, hk⟩ := decode_pair_fields hr
  change some (decodeNat (firstFrame x)) = some p at hp
  change some (decodeNat (afterFrame (afterFrame x))) = some k at hk
  rw [decode_list_nat] at hs
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hs
  have hj : all2 job x (firstFrame (afterFrame x)) w = true ↔
      List.Forall₂ (Matches p k) (bs.map decodeNat) rs := by
    rw [List.forall₂_map_left_iff, List.forall₂_iff_zip]
    simp only [all2, hb, hw, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Prod.forall, job_iff (Option.some.inj hp) (Option.some.inj hk)]
  have ht : all2 follows [] (delimit [] ++ w) (w ++ delimit []) = true ↔
      List.Forall₂ (fun r q => follows [] r q = true) ([] :: rs) (rs ++ [[]]) := by
    have hl : delimit [] ++ w = (([] :: rs).map delimit).flatten := by
      rw [blocks_decode_sound hw]; rfl
    have hr' : w ++ delimit [] = ((rs ++ [[]]).map delimit).flatten := by
      rw [blocks_decode_sound hw]; simp
    rw [hl, hr', all2_frames, List.forall₂_iff_zip]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall]
  simp only [verify, Bool.and_eq_true, hx, Option.isSome_some, true_and, decide_eq_true_eq,
    Option.some.inj hp, hj, ht, allF, hw, List.all_eq_true, WellFormed, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun hjobs => ?_
  have hpos : ∀ r ∈ rs, 0 < tag r := by
    intro r hmem
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hmem
    exact (hjobs.get (by rw [hjobs.length_eq]; exact j.isLt) j.isLt).1
  rw [shifted_iff [] rs hpos]
  have : Trans (fun r q => tag r < tag q) (fun r q => tag r < tag q)
      (fun r q => tag r < tag q) := ⟨fun hab hbc => lt_trans hab hbc⟩
  exact and_congr_left fun _ => ⟨fun h => h.tail.pairwise,
    fun h => (List.pairwise_cons.mpr ⟨hpos, h⟩).isChain⟩

private theorem sound {x w : Bits} {i : TwoMachineSingleServerEqualProcessingMakespanInstance}
    (hx : bitDecode x = some i) (hv : verify (x, w) = true) :
    WellFormed i ∧ TwoMachineSingleServerEqualProcessingMakespanFeasible i := by
  cases hw : undelimitBlocks w with
  | none => simp [verify, allF, hw] at hv
  | some rs =>
    obtain ⟨hpos, hjobs, htags, hpairs⟩ := (verify_iff hx hw).mp hv
    let index := Fin.cast hjobs.length_eq
    let row := fun j => rs.get (index j)
    have hm (j) : Matches i.1 i.2.2 (i.2.1.get j) (row j) :=
      hjobs.get j.isLt (index j).isLt
    have hmono : StrictMono (fun j => tag (row j)) :=
      fun j k hjk => List.pairwise_iff_get.mp htags (index j) (index k) hjk
    have hsep (j k) (hne : j ≠ k) := (compatible_iff (row j) (row k)).mp
      (hpairs _ (List.get_mem _ _) _ (List.get_mem _ _)) (hmono.injective.ne hne)
    refine ⟨hpos, fun j => machine (row j), fun j => decodeNat (start (row j)), ⟨?_, ?_⟩, ?_⟩
    · intro j k hne
      rw [(hm j).2.1, (hm k).2.1]
      exact (hsep j k hne).1
    · intro j k hne heq
      rw [(hm j).2.2.1, (hm k).2.2.1]
      exact (hsep j k hne).2 heq
    · intro j
      exact (hm j).2.2.1.trans_le (hm j).2.2.2

/-! ### Encoding a feasible schedule -/

private def scheduleRow (i : TwoMachineSingleServerEqualProcessingMakespanInstance)
    (μ : Fin i.2.1.length → Fin 2) (t : Fin i.2.1.length → ℕ) (j : Fin i.2.1.length) : Bits :=
  let u := t j + i.2.1.get j
  delimit (encodeNat (j.val + 1)) ++ (delimit (encodeNat (t j)) ++
    (delimit (encodeNat u) ++ (delimit (encodeNat (u + i.1)) ++ [decide (μ j = 1)])))

-- For an input of length N the tag j + 1 and each time use at most N + 1 bits.
-- Framing these four numbers, adding a machine bit and framing the row costs
-- at most 2 * (4 * (2 * (N + 1) + 1) + 1) + 1 bits per job.
private theorem complete {x : Bits} {i : TwoMachineSingleServerEqualProcessingMakespanInstance}
    (hx : bitDecode x = some i)
    (h : WellFormed i ∧ TwoMachineSingleServerEqualProcessingMakespanFeasible i) :
    ∃ w : Bits, w.length ≤ x.length * (16 * (x.length + 1) + 11) ∧ verify (x, w) = true := by
  obtain ⟨hp, μ, t, ⟨hs, hm⟩, hd⟩ := h
  let row := scheduleRow i μ t
  let rs := List.ofFn row
  refine ⟨(rs.map delimit).flatten, ?_, ?_⟩
  · have hn := decoded_middle_list_length_le hx
    have hk : i.2.2.size ≤ x.length + 1 := by
      have hk' := (decode_pair_fields (decode_pair_fields hx).2).2
      change some (decodeNat (afterFrame (afterFrame x))) = some i.2.2 at hk'
      have hb := length_normalizeNat_le (afterFrame (afterFrame x))
      rw [normalizeNat_eq_encode_decode, Option.some.inj hk',
        BinaryNatEncoding.length_encodeNat] at hb
      have := (length_afterFrame_le (afterFrame x)).trans (length_afterFrame_le x)
      omega
    rw [List.length_flatten]
    refine (List.sum_le_length_nsmul _ (16 * (x.length + 1) + 11) ?_).trans ?_
    · intro n hn'
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hn'
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      have ht := Nat.size_le_size (show t j ≤ i.2.2 by have := hd j; omega)
      have hu := Nat.size_le_size (show t j + i.2.1.get j ≤ i.2.2 by have := hd j; omega)
      have hv := Nat.size_le_size (hd j)
      have hj : (j.val + 1).size ≤ x.length :=
        (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.le_trans j.isLt hn)
      simp only [row, scheduleRow, length_delimit, List.length_append,
        BinaryNatEncoding.length_encodeNat, List.length_cons, List.length_nil]
      omega
    · simpa [rs] using Nat.mul_le_mul_right (16 * (x.length + 1) + 11) hn
  · rw [verify_iff hx (undelimitBlocks_flatten_delimit rs)]
    refine ⟨hp, List.forall₂_of_length_eq_of_get (by simp [rs]) ?_, List.pairwise_ofFn.mpr ?_, ?_⟩
    · intro n hn hr
      simpa only [Matches, rs, List.get_eq_getElem, List.getElem_ofFn, row, scheduleRow,
        tag, start, loaded, finish, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
        Nat.succ_pos, true_and] using hd ⟨n, hn⟩
    · intro j l hjl
      simpa only [row, scheduleRow, tag, firstFrame_delimit, decode_encodeNat, Nat.succ_lt_succ_iff]
        using (show j.val < l.val from hjl)
    · intro r hr q hq
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hq
      rw [compatible_iff]
      intro hne
      have hjl : j ≠ l := fun he => hne (congrArg (tag ∘ row) he)
      have side_eq (m : Fin 2) : (if decide (m = 1) then (1 : Fin 2) else 0) = m := by
        revert m
        decide
      simpa only [row, scheduleRow, machine, side, start, loaded, finish, firstFrame_delimit,
        afterFrame_delimit, List.headD_cons, side_eq, decode_encodeNat] using
        And.intro (hs j l hjl) (hm j l hjl)

/-- **TWO PARALLEL MACHINES WITH A SINGLE SERVER, equal processing times, makespan
(`P2;S1|p_i=p|C_max`) belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem twoMachineSingleServerEqualProcessingMakespan_mem_NP :
    twoMachineSingleServerEqualProcessingMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 16 * (Polynomial.X + 1) + Polynomial.C 11),
    verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TwoMachineSingleServerEqualProcessingMakespanInstance) x with
  | none => simp [twoMachineSingleServerEqualProcessingMakespanDec, verify, hx]
  | some i =>
    simp only [twoMachineSingleServerEqualProcessingMakespanDec, hx, decide_eq_true_eq]
    constructor
    · intro h
      simpa using complete hx h
    · rintro ⟨w, -, hw⟩
      exact sound hx hw

end MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerEqualProcessingMakespan
