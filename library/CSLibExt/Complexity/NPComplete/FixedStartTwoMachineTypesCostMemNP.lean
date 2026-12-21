/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FixedStartTwoMachineTypesCostDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Fixed starts and two machine types: membership in NP

The certificate gives two machine counts and rows `(job index, machine number)`, numbering
slow machines first. Positive costs bound the *sum* of the counts by the budget. Thus even
without removing idle machines, each machine number has a binary representation no longer
than the budget's. The verifier never enumerates the machines.

Rows need not be sorted or unique. We require a row for job zero if it exists, and for the
successor of each listed job if that successor exists. This covers every job by induction.
Since we check compatibility across all rows for distinct jobs, choosing any one row per job
then gives a schedule. In particular, identical input tasks still have distinct indices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FixedStartTwoMachineTypesCost

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Input := FixedStartTwoMachineTypesCostInstance

/-! ### The verifier -/

private def taskOK (_ t : Bits) : Bool :=
  let q := decodeNat (afterFrame (afterFrame t))
  decide (0 < q) && decide (q < decodeNat (firstFrame (afterFrame t)))

private def affordable (prices s f : Bits) : Bool :=
  let cs := decodeNat (firstFrame prices)
  let cf := decodeNat (firstFrame (afterFrame prices))
  let budget := decodeNat (afterFrame (afterFrame prices))
  decide (0 < cs) && decide (cs < cf) &&
    !decide (budget < decodeNat s * cs + decodeNat f * cf)

private def job (a : Bits) := decodeNat (firstFrame a)
private def machine (a : Bits) := decodeNat (afterFrame a)

-- The witness format only needs total projections from each row to two numbers.
private def covered (js rs j : Bits) : Bool :=
  !frameLt j js || anyF (fun k a => decide (decodeNat k = job a)) j rs

private def start (js a : Bits) := decodeNat (firstFrame (frameAt (firstFrame a) js))

private def finish (js s a : Bits) :=
  let times := afterFrame (frameAt (firstFrame a) js)
  start js a + decodeNat (if decide (machine a < decodeNat s) then firstFrame times
    else afterFrame times)

private def compatible (js s a b : Bits) : Bool :=
  decide (job a = job b) || !decide (machine a = machine b) ||
    !decide (start js b < finish js s a) || !decide (start js a < finish js s b)

-- The outer loop carries the task list and the certificate. The inner loop only needs
-- the task list, the boundary between machine types, and the outer row.
private def rowOK (d a : Bits) : Bool :=
  let js := firstFrame d
  let s := firstFrame (afterFrame d)
  let f := firstFrame (afterFrame (afterFrame d))
  let rs := afterFrame (afterFrame (afterFrame d))
  decide (machine a < decodeNat s + decodeNat f) && covered js rs (encodeNat (job a + 1)) &&
    allF (fun c b => compatible (firstFrame c) (firstFrame (afterFrame c))
      (afterFrame (afterFrame c)) b) (delimit js ++ (delimit s ++ a)) rs

private def check (x w : Bits) : Bool :=
  let js := firstFrame x
  let rs := afterFrame (afterFrame w)
  allF taskOK [] js && affordable (afterFrame x) (firstFrame w) (firstFrame (afterFrame w)) &&
    covered js rs [] && allF rowOK (delimit js ++ w) rs

private def verify (p : Bits × Bits) : Bool :=
  (bitDecode (α := Input) p.1).isSome && check p.1 p.2

/-! ### Reading a successful check -/

private theorem check_iff {x w : Bits} {i : Input} {rs : List Bits}
    (hx : bitDecode x = some i) (hr : undelimitBlocks (afterFrame (afterFrame w)) = some rs) :
    check x w = true ↔
      WellFormed i ∧
      decodeNat (firstFrame w) * i.2.1 + decodeNat (firstFrame (afterFrame w)) * i.2.2.1 ≤ i.2.2.2 ∧
      (0 < i.1.length → ∃ a ∈ rs, 0 = job a) ∧
      ∀ a ∈ rs, machine a < decodeNat (firstFrame w) + decodeNat (firstFrame (afterFrame w)) ∧
        (job a + 1 < i.1.length → ∃ b ∈ rs, job a + 1 = job b) ∧
        ∀ b ∈ rs, compatible (firstFrame x) (firstFrame w) a b = true := by
  obtain ⟨hj, hp⟩ := decode_pair_fields hx
  obtain ⟨hs, ht⟩ := decode_pair_fields hp
  obtain ⟨hf, hB⟩ := decode_pair_fields ht
  have jobs : allF taskOK [] (firstFrame x) =
      i.1.all fun t => decide (0 < t.2.2) && decide (t.2.2 < t.2.1) := by
    apply allF_decode hj
    intro p t h
    obtain ⟨hu, hv⟩ := decode_pair_fields (decode_pair_fields h).2
    simp only [taskOK, Option.some.inj hu, Option.some.inj hv]
  simp only [check, jobs]
  simp only [affordable, Option.some.inj hs, Option.some.inj hf, Option.some.inj hB,
    allF, hr, List.all_eq_true, rowOK, firstFrame_delimit, afterFrame_delimit, covered,
    frameLt_decode hj, anyF, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, decode_encodeNat,
    show decodeNat [] = 0 from rfl, WellFormed, and_assoc, ← not_lt, or_iff_not_imp_left,
    not_not]

private theorem times_eq {x s a : Bits} {i : Input} (hx : bitDecode x = some i)
    {j : Fin i.1.length} (hj : job a = j.val) {mf : ℕ} {m : Fin (decodeNat s) ⊕ Fin mf}
    (hm : machine a = (finSumFinEquiv m).val) :
    start (firstFrame x) a = release i j ∧
    finish (firstFrame x) s a = release i j + duration i j m := by
  have ht : bitDecode (frameAt (firstFrame a) (firstFrame x)) = some (i.1.get j) := by
    have h := frameAt_decode (decode_pair_fields hx).1 (j := firstFrame a)
      (hj.trans_lt j.isLt)
    simpa only [List.get_eq_getElem, show decodeNat (firstFrame a) = j.val from hj] using h
  obtain ⟨hr, hp⟩ := decode_pair_fields ht
  obtain ⟨hu, hv⟩ := decode_pair_fields hp
  simp only [finish, start, Option.some.inj hr, hm, release, true_and]
  cases m with
  | inl k => simp [duration, k.isLt, Option.some.inj hu]
  | inr k => simp [duration, Option.some.inj hv]

private theorem compatible_iff {x s a b : Bits} {i : Input} (hx : bitDecode x = some i)
    {j k : Fin i.1.length} (hj : job a = j.val) (hk : job b = k.val)
    {ms mf : ℕ} (hs : decodeNat s = ms) {u v : Fin ms ⊕ Fin mf}
    (hu : machine a = (finSumFinEquiv u).val) (hv : machine b = (finSumFinEquiv v).val) :
    compatible (firstFrame x) s a b = true ↔
      (j ≠ k → u = v → release i j + duration i j u ≤ release i k ∨
        release i k + duration i k v ≤ release i j) := by
  subst ms
  obtain ⟨hja, hjb⟩ := times_eq hx hj hu
  obtain ⟨hka, hkb⟩ := times_eq hx hk hv
  simp only [compatible, hja, hjb, hka, hkb, hj, hk, hu, hv, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Fin.val_inj,
    EmbeddingLike.apply_eq_iff_eq, not_lt, or_assoc]
  tauto

private theorem sound {x w : Bits} {i : Input} (hx : bitDecode x = some i) (h : check x w) :
    WellFormed i ∧ FixedStartTwoMachineTypesCostFeasible i := by
  cases hr : undelimitBlocks (afterFrame (afterFrame w)) with
  | none => simp [check, allF, hr] at h
  | some rs =>
    obtain ⟨hw, hc, hzero, rows⟩ := (check_iff hx hr).mp h
    have cover (n : ℕ) (hn : n < i.1.length) : ∃ a ∈ rs, n = job a := by
      induction n with
      | zero => exact hzero hn
      | succ n ih =>
        obtain ⟨a, ha, rfl⟩ := ih (by omega)
        exact (rows a ha).2.1 hn
    choose r hr' hj using fun j : Fin i.1.length => cover j.val j.isLt
    let σ (j : Fin i.1.length) :
        Fin (decodeNat (firstFrame w)) ⊕ Fin (decodeNat (firstFrame (afterFrame w))) :=
      finSumFinEquiv.symm ⟨machine (r j), (rows _ (hr' j)).1⟩
    have hm (j) : machine (r j) = (finSumFinEquiv (σ j)).val := by simp [σ]
    refine ⟨hw, _, _, σ, hc, fun j k => ?_⟩
    exact (compatible_iff hx (hj j).symm (hj k).symm rfl (hm j) (hm k)).mp
      ((rows _ (hr' j)).2.2 _ (hr' k))

/-! ### A short certificate from a schedule -/

private def entry {n ms mf : ℕ} (σ : Fin n → Fin ms ⊕ Fin mf) (j : Fin n) : Bits :=
  delimit (encodeNat j.val) ++ encodeNat (finSumFinEquiv (σ j)).val

private def witness {n ms mf : ℕ} (σ : Fin n → Fin ms ⊕ Fin mf) : Bits :=
  delimit (encodeNat ms) ++ (delimit (encodeNat mf) ++
    ((List.ofFn (entry σ)).map delimit).flatten)

private theorem complete {x : Bits} {i : Input} (hx : bitDecode x = some i) (hw : WellFormed i)
    {ms mf : ℕ} (σ : Fin i.1.length → Fin ms ⊕ Fin mf)
    (hc : ms * i.2.1 + mf * i.2.2.1 ≤ i.2.2.2)
    (hd : ∀ j k, j ≠ k → σ j = σ k → release i j + duration i j (σ j) ≤ release i k ∨
      release i k + duration i k (σ k) ≤ release i j) : check x (witness σ) = true := by
  have hr : undelimitBlocks (afterFrame (afterFrame (witness σ))) =
      some (List.ofFn (entry σ)) := by
    simp only [witness, afterFrame_delimit, undelimitBlocks_flatten_delimit]
  have hj (j) : job (entry σ j) = j.val := by simp [job, entry]
  have hm (j) : machine (entry σ j) = (finSumFinEquiv (σ j)).val := by simp [machine, entry]
  have cover (n) (hn : n < i.1.length) : ∃ a ∈ List.ofFn (entry σ), n = job a :=
    ⟨_, List.mem_ofFn.mpr ⟨⟨n, hn⟩, rfl⟩, (hj ⟨n, hn⟩).symm⟩
  apply (check_iff hx hr).mpr
  simp only [witness, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
    List.forall_mem_ofFn_iff]
  refine ⟨hw, hc, cover 0, fun j => ⟨?_, cover _, fun k => ?_⟩⟩
  · rw [hm]
    exact (finSumFinEquiv (σ j)).isLt
  · exact (compatible_iff hx (hj j) (hj k) (decode_encodeNat ms) (hm j) (hm k)).mpr (hd j k)

private theorem witness_bound {x : Bits} {i : Input} (hx : bitDecode x = some i)
    (hw : WellFormed i) {ms mf : ℕ} (σ : Fin i.1.length → Fin ms ⊕ Fin mf)
    (hc : ms * i.2.1 + mf * i.2.2.1 ≤ i.2.2.2) :
    (witness σ).length ≤ 9 * (x.length + 1) ^ 2 := by
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  have hcount : ms + mf ≤ i.2.2.2 :=
    (Nat.add_le_add (Nat.le_mul_of_pos_right ms hw.2.1)
      (Nat.le_mul_of_pos_right mf (hw.2.1.trans hw.2.2))).trans hc
  have hsize : (ms + mf).size ≤ x.length + 1 := by
    apply (Nat.size_le_size hcount).trans
    obtain ⟨_, _, rfl, -, h⟩ := decoded_pair_parts hx
    obtain ⟨_, _, rfl, -, h'⟩ := decoded_pair_parts h
    obtain ⟨_, b, rfl, -, hb⟩ := decoded_pair_parts h'
    have hnorm := Cslib.Complexity.FramedCNF.length_normalizeNat_le b
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, Option.some.inj hb] at hnorm
    apply hnorm.trans
    simp only [List.length_append]
    omega
  have hrows : (((List.ofFn (entry σ)).map delimit).flatten).length ≤
      x.length * (9 * (x.length + 1)) := by
    rw [List.length_flatten]
    refine (List.sum_le_length_nsmul _ (9 * (x.length + 1)) ?_).trans ?_
    · simp only [List.forall_mem_map, List.forall_mem_ofFn_iff]
      intro j
      have hj : j.val.size ≤ j.val := Nat.size_le.mpr Nat.lt_two_pow_self
      have hm := (Nat.size_le_size (finSumFinEquiv (σ j)).isLt.le).trans hsize
      simp only [entry, length_delimit, List.length_append, BinaryNatEncoding.length_encodeNat]
      omega
    · simp only [List.length_map, List.length_ofFn, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hn
  have hs := (Nat.size_le_size (Nat.le_add_right ms mf)).trans hsize
  have hf := (Nat.size_le_size (Nat.le_add_left mf ms)).trans hsize
  simp only [witness, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  rw [sq, Nat.mul_left_comm 9, Nat.add_mul x.length 1, one_mul]
  omega

/-! ### Polynomial time on raw bit strings -/

private theorem polyAffordable {p s f : Bits → Bits} (hp : IsPolyTime p) (hs : IsPolyTime s)
    (hf : IsPolyTime f) : IsPolyTime fun z => affordable (p z) (s z) (f z) := by
  have cs := hp.comp polyFirstFrame
  have cf := (hp.comp polyAfterFrame).comp polyFirstFrame
  have budget := (hp.comp polyAfterFrame).comp polyAfterFrame
  have cost := polyEncodeAdd (polyEncodeMul hs cs) (polyEncodeMul hf cf)
  have cmp := polyNotB (polyNatLt budget cost)
  simp only [decode_encodeNat] at cmp
  exact combine Bool.and (combine Bool.and (polyNatLt (polyConst []) cs) (polyNatLt cs cf)) cmp

private theorem polyCovered {js rs j : Bits → Bits} (hjs : IsPolyTime js) (hrs : IsPolyTime rs)
    (hj : IsPolyTime j) : IsPolyTime fun z => covered (js z) (rs z) (j z) :=
  combine Bool.or (polyNotB (polyFrameLt hj hjs))
    (polyAnyF (P := fun k a => decide (decodeNat k = job a))
      (polyNatEq polyFirstFrame (polyAfterFrame.comp polyFirstFrame)) hj hrs)

private theorem polyCompatible {js s a b : Bits → Bits} (hjs : IsPolyTime js)
    (hs : IsPolyTime s) (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun z => compatible (js z) (s z) (a z) (b z) := by
  have before {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
      IsPolyTime fun z => !decide (start (js z) (v z) < finish (js z) (s z) (u z)) := by
    have t := polyFrameAt (hu.comp polyFirstFrame) hjs
    have times := t.comp polyAfterFrame
    have dur := polyIte (polyNatLt (hu.comp polyAfterFrame) hs)
      (times.comp polyFirstFrame) (times.comp polyAfterFrame)
    have endTime := polyEncodeAdd (t.comp polyFirstFrame) dur
    have next := (polyFrameAt (hv.comp polyFirstFrame) hjs).comp polyFirstFrame
    have cmp := polyNotB (polyNatLt next endTime)
    simp only [decode_encodeNat] at cmp
    exact cmp
  have sameJob := polyNatEq (ha.comp polyFirstFrame) (hb.comp polyFirstFrame)
  have sameMachine := polyNatEq (ha.comp polyAfterFrame) (hb.comp polyAfterFrame)
  exact combine Bool.or (combine Bool.or (combine Bool.or sameJob (polyNotB sameMachine))
    (before ha hb)) (before hb ha)

private theorem polyRowOK : IsPolyTime fun z => rowOK (firstFrame z) (afterFrame z) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have js := F.comp F
  have w := F.comp A
  have s := w.comp F
  have f := (w.comp A).comp F
  have rs := (w.comp A).comp A
  have bound := polyNatLt (A.comp A) (polyEncodeAdd s f)
  simp only [decode_encodeNat] at bound
  have step := polyCovered js rs (polyEncodeAdd (A.comp F) (polyConst [true]))
  refine combine Bool.and (combine Bool.and bound step) ?_
  exact polyAllF (P := fun c b => compatible (firstFrame c) (firstFrame (afterFrame c))
    (afterFrame (afterFrame c)) b) (polyCompatible js s (w.comp A) A)
      (polyPack js (polyPack s A)) rs

private theorem polyVerify : IsPolyTime verify := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have readBits : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := F.comp readBits
  have w := A.comp readBits
  have js := x.comp F
  have rs := (w.comp A).comp A
  have triple := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have parse : PolyDecodable Input := polyDecodable_prod (polyDecodable_list triple) triple
  have q := (A.comp A).comp A
  have tasks := polyAllF (P := taskOK) (combine Bool.and (polyNatLt (polyConst []) q)
    (polyNatLt q ((A.comp A).comp F))) (polyConst []) js
  have cost := polyAffordable (x.comp A) (w.comp F) ((w.comp A).comp F)
  have rows := polyAllF (P := rowOK) polyRowOK (polyPack js w) rs
  have ok := combine Bool.and (combine Bool.and (combine Bool.and tasks cost)
    (polyCovered js rs (polyConst []))) rows
  apply polyFromRaw (combine Bool.and (parse _ x) ok)
  rintro ⟨u, v⟩
  rw [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify, check]

/-- **SCHEDULING TO MINIMIZE MACHINE COST (two machine types, fixed start times) belongs to NP.**
A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem fixedStartTwoMachineTypesCost_mem_NP :
    fixedStartTwoMachineTypesCostDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 9 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [fixedStartTwoMachineTypesCostDec, hx, verify]
  | some i =>
    simp only [fixedStartTwoMachineTypesCostDec, verify, hx, Option.isSome_some, Bool.true_and,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hw, ms, mf, σ, hc, hd⟩
      exact ⟨witness σ, by simpa using witness_bound hx hw σ hc, complete hx hw σ hc hd⟩
    · rintro ⟨w, -, h⟩
      exact sound hx h

end MetaMathlibExt.Complexity.NPComplete.FixedStartTwoMachineTypesCost
