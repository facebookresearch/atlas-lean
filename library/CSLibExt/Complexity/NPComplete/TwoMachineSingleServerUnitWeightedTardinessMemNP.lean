/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedTardinessCertificate
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Two machines, one server and unit processing times: weighted tardiness belongs to NP

The certificate augments a short schedule with prefix costs and a list of indices. The verifier
requires index zero and a successor for each job index, so even an unordered list with repetitions
covers every job. All reads of the schedule and costs are by index. Pairwise checks allow empty
setups. For completion time `C`, weight `w` and due date `d`, the next prefix budget `b'` must
satisfy `b ≤ b'` and `b + w * C ≤ b' + w * d`. Together these say that the increase covers the
weighted tardiness, without computing a binary subtraction. Index `n` checks the final budget
against the input bound. The initial budget need not be zero for soundness: it is nonnegative.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedTardiness

open BitstringEncoding Computability ComplexityTheory Finset
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Inst := TwoMachineSingleServerUnitInstance

-- A context packs the input followed by the certificate. Only the index list needs decoding:
-- arbitrary payloads in the other three positions still give total functions on indices.
private def ctx (x w : Bits) := delimit x ++ w
private def jobs (c : Bits) := firstFrame (firstFrame c)
private def limit (c : Bits) := decodeNat (afterFrame (firstFrame c))
private def keys (c : Bits) := firstFrame (afterFrame c)
private def totals (c : Bits) := firstFrame (afterFrame (afterFrame c))
private def plan (c : Bits) := afterFrame (afterFrame (afterFrame c))
private def budget (c : Bits) (j : ℕ) := decodeNat (frameAt (encodeNat j) (totals c))
private def machine (c : Bits) (j : ℕ) := decodeNat (frameAt (encodeNat j) (firstFrame (plan c)))
private def start (c : Bits) (j : ℕ) := decodeNat (frameAt (encodeNat j) (afterFrame (plan c)))
private def job (c : Bits) (j : ℕ) := frameAt (encodeNat j) (jobs c)
private def setup (c : Bits) (j : ℕ) := decodeNat (firstFrame (job c j))
private def weight (c : Bits) (j : ℕ) := decodeNat (firstFrame (afterFrame (job c j)))
private def due (c : Bits) (j : ℕ) := decodeNat (afterFrame (afterFrame (job c j)))
private def loaded (c : Bits) (j : ℕ) := start c j + setup c j

private def compatible (c : Bits) (j k : ℕ) : Bool :=
  !frameLt (encodeNat k) (jobs c) || decide (j = k) ||
    ((decide (setup c j = 0) || decide (setup c k = 0) ||
      !decide (start c k < loaded c j) || !decide (start c j < loaded c k)) &&
    (!decide (machine c j = machine c k) || decide (loaded c j < start c k) ||
      decide (loaded c k < start c j)))

private def pairTest (z p : Bits) :=
  compatible (afterFrame z) (decodeNat (firstFrame z)) (decodeNat p)

private def containsIndex (s : Bits) (j : ℕ) :=
  anyF (fun a b => decide (decodeNat a = decodeNat b)) (encodeNat j) s

private def row (c : Bits) (j : ℕ) : Bool :=
  (frameCountEq (encodeNat j) (jobs c) && !decide (limit c < budget c j)) ||
    (frameLt (encodeNat j) (jobs c) && containsIndex (keys c) (j + 1) &&
      decide (machine c j < 2) && !decide (budget c (j + 1) < budget c j) &&
      !decide (budget c (j + 1) + weight c j * due c j <
        budget c j + weight c j * (loaded c j + 1)) &&
      allF pairTest (delimit (encodeNat j) ++ c) (keys c))

private def check (c : Bits) : Bool :=
  (bitDecode (α := Inst) (firstFrame c)).isSome &&
    (bitDecode (α := List ℕ) (keys c)).isSome && containsIndex (keys c) 0 &&
    allF (fun z p => row z (decodeNat p)) c (keys c)

private theorem key_mem {s : Bits} {ks : List ℕ} (h : bitDecode s = some ks) (j : ℕ) :
    containsIndex s j = true ↔ j ∈ ks := by
  unfold containsIndex
  rw [anyF_decode (Q := fun k => decide (j = k)) h (by
    intro p k hp
    have he : decodeNat p = k := Option.some.inj hp
    simp only [decode_encodeNat, he])]
  simp

private theorem check_spec (c : Bits) : check c = true ↔
    ∃ (i : Inst) (ks : List ℕ), bitDecode (firstFrame c) = some i ∧
      bitDecode (keys c) = some ks ∧ 0 ∈ ks ∧ ∀ j ∈ ks, row c j = true := by
  unfold check
  cases hi : bitDecode (α := Inst) (firstFrame c) with
  | none => simp
  | some i =>
    cases hk : bitDecode (α := List ℕ) (keys c) with
    | none => simp
    | some ks =>
      rw [allF_decode (Q := row c) hk (by
        intro p k hp
        exact congrArg (row c) (show decodeNat p = k from Option.some.inj hp))]
      simp [key_mem hk]

private theorem disjoint_slots (a b d e : ℕ) :
    Disjoint (Ico a (a + d)) (Ico b (b + e)) ↔ d = 0 ∨ e = 0 ∨ a + d ≤ b ∨ b + e ≤ a := by
  rw [disjoint_left]
  constructor
  · intro h
    by_contra! hn
    exact h (a := max a b) (mem_Ico.mpr (by omega)) (mem_Ico.mpr (by omega))
  · intro h x hx hy
    rw [mem_Ico] at hx hy
    omega

private theorem compatible_spec {c : Bits} {i : Inst} (hi : bitDecode (firstFrame c) = some i)
    (j k : ℕ) : compatible c j k = true ↔ k < i.1.length → j ≠ k →
      Disjoint (Ico (start c j) (loaded c j)) (Ico (start c k) (loaded c k)) ∧
      (machine c j = machine c k → Disjoint (Ico (start c j) (loaded c j + 1))
        (Ico (start c k) (loaded c k + 1))) := by
  have hj : bitDecode (jobs c) = some i.1 := (decode_pair_fields hi).1
  simp only [compatible, frameLt_decode hj, decode_encodeNat, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Nat.not_lt]
  simp only [loaded, Nat.add_assoc, disjoint_slots]
  omega

private theorem row_spec {c : Bits} {i : Inst} {ks : List ℕ}
    (hi : bitDecode (firstFrame c) = some i) (hk : bitDecode (keys c) = some ks) (j : ℕ) :
    row c j = true ↔ (i.1.length = j ∧ budget c j ≤ i.2) ∨
      (j < i.1.length ∧ j + 1 ∈ ks ∧ machine c j < 2 ∧
        budget c j + weight c j * (loaded c j + 1 - due c j) ≤ budget c (j + 1) ∧
        ∀ k ∈ ks, compatible c j k = true) := by
  have hj : bitDecode (jobs c) = some i.1 := (decode_pair_fields hi).1
  have hl : limit c = i.2 := Option.some.inj (decode_pair_fields hi).2
  unfold row
  rw [allF_decode (Q := compatible c j) hk (by
    intro p k hp
    have he : decodeNat p = k := Option.some.inj hp
    simp only [pairTest, afterFrame_delimit, firstFrame_delimit, he, decode_encodeNat])]
  simp only [frameCountEq_decode hj, frameLt_decode hj, decode_encodeNat, hl, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    Nat.not_lt, key_mem hk, List.all_eq_true, Nat.mul_sub, and_assoc]
  have hiff : ∀ a b u v : ℕ, (a ≤ b ∧ a + u ≤ b + v) ↔ a + (u - v) ≤ b := by
    intros; omega
  simp only [← hiff, and_assoc]

private theorem fields {c : Bits} {i : Inst} (hi : bitDecode (firstFrame c) = some i)
    (j : Fin i.1.length) : setup c j = (i.1.get j).1 ∧ weight c j = (i.1.get j).2.1 ∧
      due c j = (i.1.get j).2.2 := by
  have hj : bitDecode (jobs c) = some i.1 := (decode_pair_fields hi).1
  have he := frameAt_decode hj (j := encodeNat j.val) (by simp)
  simp only [decode_encodeNat] at he
  obtain ⟨ha, hbc⟩ := decode_pair_fields he
  obtain ⟨hb, hc⟩ := decode_pair_fields hbc
  exact ⟨Option.some.inj ha, Option.some.inj hb, Option.some.inj hc⟩

private def charge (i : Inst) (t : Fin i.1.length → ℕ) (j : ℕ) :=
  if h : j < i.1.length then i.1[j].2.1 * (t ⟨j, h⟩ + i.1[j].1 + 1 - i.1[j].2.2) else 0

private theorem charge_eq {c : Bits} {i : Inst} (hi : bitDecode (firstFrame c) = some i)
    {t : Fin i.1.length → ℕ} (j : Fin i.1.length) (ht : start c j = t j) :
    weight c j * (loaded c j + 1 - due c j) = charge i t j := by
  obtain ⟨hs, hw, hd⟩ := fields hi j
  rw [loaded, hs, hw, hd, ht, charge, dite_eq_left j.isLt]
  rfl

private theorem cost_eq (i : Inst) (t : Fin i.1.length → ℕ) :
    (∑ j, (i.1.get j).2.1 * (t j + (i.1.get j).1 + 1 - (i.1.get j).2.2)) =
      ∑ j ∈ range i.1.length, charge i t j := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  rw [charge, dite_eq_left j.isLt]
  rfl

private theorem sound {c : Bits} {i : Inst} {ks : List ℕ}
    (hi : bitDecode (firstFrame c) = some i) (hk : bitDecode (keys c) = some ks)
    (hz : 0 ∈ ks) (hr : ∀ j ∈ ks, row c j = true) :
    TwoMachineSingleServerUnitWeightedTardinessFeasible i := by
  have rows (j) (h : j ∈ ks) := (row_spec hi hk j).mp (hr j h)
  have cover (j) (hj : j ≤ i.1.length) : j ∈ ks := by
    induction j with
    | zero => exact hz
    | succ j ih =>
      exact ((rows j (ih (by omega))).resolve_left (by omega)).2.1
  have step (j : Fin i.1.length) :=
    (rows j.val (cover _ j.isLt.le)).resolve_left (by omega)
  let μ := fun j : Fin i.1.length => (⟨machine c j, (step j).2.2.1⟩ : Fin 2)
  let t := fun j : Fin i.1.length => start c j
  have pairs (j k : Fin i.1.length) (hne : j ≠ k) :=
    (compatible_spec hi j k).mp ((step j).2.2.2.2 k (cover _ k.isLt.le)) k.isLt
      (fun e => hne (Fin.ext e))
  refine ⟨μ, t, ⟨?_, ?_⟩, ?_⟩
  · intro j k hne
    simpa only [loaded, (fields hi j).1, (fields hi k).1, t] using (pairs j k hne).1
  · intro j k hne he
    simpa only [loaded, (fields hi j).1, (fields hi k).1, t] using
      (pairs j k hne).2 (congrArg Fin.val he)
  · have bound (j : ℕ) (hj : j ≤ i.1.length) :
        ∑ k ∈ range j, charge i t k ≤ budget c j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [sum_range_succ, ← charge_eq hi ⟨j, hj⟩ (t := t) rfl]
        exact (Nat.add_le_add_right (ih (by omega)) _).trans (step ⟨j, hj⟩).2.2.2.1
    rw [cost_eq]
    exact (bound _ le_rfl).trans ((rows _ (cover _ le_rfl)).resolve_right (by omega)).2

private def prefixCost (i : Inst) (t : Fin i.1.length → ℕ) (j : ℕ) :=
  ∑ k ∈ range j, charge i t k

private def witness (i : Inst) (μ : Fin i.1.length → Fin 2) (t : Fin i.1.length → ℕ) :=
  delimit (bitEncode (List.range (i.1.length + 1))) ++
    (delimit (bitEncode (List.ofFn fun j : Fin (i.1.length + 1) => prefixCost i t j)) ++
      bitEncode (List.ofFn fun j => (μ j).val, List.ofFn t))

private theorem schedule_read {n : ℕ} (f : Fin n → ℕ) (j : Fin n) :
    decodeNat (frameAt (encodeNat j.val) (bitEncode (List.ofFn f))) = f j := by
  have h := frameAt_decode (bitDecode_bitEncode (List.ofFn f)) (j := encodeNat j.val) (by simp)
  simp only [decode_encodeNat, List.getElem_ofFn] at h
  exact Option.some.inj h

private theorem complete {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    (μ : Fin i.1.length → Fin 2) (t : Fin i.1.length → ℕ)
    (hf : IsSingleServerSchedule 2 (fun j => (i.1.get j).1) (fun _ => 1) μ t)
    (hc : (∑ j, (i.1.get j).2.1 * (t j + (i.1.get j).1 + 1 - (i.1.get j).2.2)) ≤ i.2) :
    check (ctx x (witness i μ t)) = true := by
  let c := ctx x (witness i μ t)
  have hi : bitDecode (firstFrame c) = some i := by simpa only [c, ctx, firstFrame_delimit]
  have hk : bitDecode (keys c) = some (List.range (i.1.length + 1)) := by
    simp only [keys, c, ctx, witness, afterFrame_delimit, firstFrame_delimit, bitDecode_bitEncode]
  have hb (j) (hj : j ≤ i.1.length) : budget c j = prefixCost i t j := by
    simp only [budget, totals, c, ctx, witness, afterFrame_delimit, firstFrame_delimit]
    exact schedule_read (fun k : Fin (i.1.length + 1) => prefixCost i t k) ⟨j, Nat.lt_succ_of_le hj⟩
  have hm (j : Fin i.1.length) : machine c j = (μ j).val := by
    simp only [machine, plan, c, ctx, witness, afterFrame_delimit]
    change decodeNat (frameAt _ (firstFrame (delimit (bitEncode (List.ofFn fun j => (μ j).val)) ++
      bitEncode (List.ofFn t)))) = _
    rw [firstFrame_delimit]
    exact schedule_read (fun k => (μ k).val) j
  have ht (j : Fin i.1.length) : start c j = t j := by
    simp only [start, plan, c, ctx, witness, afterFrame_delimit]
    change decodeNat (frameAt _ (afterFrame (delimit (bitEncode (List.ofFn fun j => (μ j).val)) ++
      bitEncode (List.ofFn t)))) = _
    rw [afterFrame_delimit]
    exact schedule_read t j
  refine (check_spec c).mpr ⟨i, _, hi, hk, by simp, ?_⟩
  intro j hj
  have hj' := List.mem_range.mp hj
  apply (row_spec hi hk j).mpr
  by_cases he : i.1.length = j
  · subst j
    left
    rw [hb _ le_rfl, prefixCost, ← cost_eq]
    exact ⟨rfl, hc⟩
  have hjn : j < i.1.length := by omega
  let a : Fin i.1.length := ⟨j, hjn⟩
  refine Or.inr ⟨hjn, List.mem_range.mpr (by omega), (hm a).trans_lt (μ a).isLt, ?_, ?_⟩
  · rw [hb j hjn.le, hb (j + 1) hjn, charge_eq hi a (ht a), prefixCost, prefixCost, sum_range_succ]
  · intro k _
    apply (compatible_spec hi j k).mpr
    intro hkn hne
    let b : Fin i.1.length := ⟨k, hkn⟩
    have hne' : a ≠ b := fun e => hne (congrArg Fin.val e)
    change _ ∧ (machine c a = machine c b → _)
    rw [hm, hm]
    constructor
    · change Disjoint (Ico (start c a) (loaded c a)) (Ico (start c b) (loaded c b))
      rw [loaded, loaded, ht, ht, (fields hi a).1, (fields hi b).1]
      exact hf.1 a b hne'
    · intro heq
      change Disjoint (Ico (start c a) (loaded c a + 1)) (Ico (start c b) (loaded c b + 1))
      rw [loaded, loaded, ht, ht, (fields hi a).1, (fields hi b).1]
      exact hf.2 a b hne' (Fin.ext heq)

private theorem witness_length {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    (μ : Fin i.1.length → Fin 2) (t : Fin i.1.length → ℕ)
    (hc : (∑ j, (i.1.get j).2.1 * (t j + (i.1.get j).1 + 1 - (i.1.get j).2.2)) ≤ i.2)
    (hs : (bitEncode (List.ofFn (fun j => (μ j).val), List.ofFn t)).length ≤
      x.length * (4 * x.length + 7) + 1) :
    (witness i μ t).length ≤ 4 * ((x.length + 1) * (2 * (x.length + 1) + 1)) + 2 +
      (x.length * (4 * x.length + 7) + 1) := by
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le (as := i.1) (b := i.2) hx
  have hr := bounded_nat_list_encode_length_le (List.range (i.1.length + 1)) (x.length + 1)
    (by simpa only [List.length_range] using Nat.succ_le_succ hn)
    (fun _ h => (List.mem_range.mp h).trans_le (Nat.succ_le_succ hn))
  have hK : i.2.size ≤ x.length + 1 := by
    obtain ⟨a, b, he, -, hb⟩ := decoded_pair_parts (a := i.1) (b := i.2) hx
    have h := length_normalizeNat_le b
    rw [normalizeNat_eq_encode_decode, show decodeNat b = i.2 from Option.some.inj hb,
      BinaryNatEncoding.length_encodeNat] at h
    rw [he, List.length_append]
    omega
  rw [cost_eq] at hc
  have hp := list_nat_encode_length_le
    (List.ofFn fun j : Fin (i.1.length + 1) => prefixCost i t j) (x.length + 1) (by
      intro v hv
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
      have hj : prefixCost i t j ≤ i.2 :=
        (sum_le_sum_of_subset (range_mono (Nat.le_of_lt_succ j.isLt))).trans hc
      exact (Nat.size_le_size hj).trans hK)
  rw [List.length_ofFn] at hp
  have hp' := hp.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hn 1))
  simp only [witness, List.length_append, length_delimit]
  omega

private theorem polyPairTest : IsPolyTime fun s => pairTest (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have C := F.comp A
  have J := (F.comp F).comp NormalizeMachine.isPolyTime_normalizeNat
  have K := A.comp NormalizeMachine.isPolyTime_normalizeNat
  have jobsP := (C.comp F).comp F
  have planP := ((C.comp A).comp A).comp A
  have sj := (polyFrameAt J jobsP).comp F
  have sk := (polyFrameAt K jobsP).comp F
  have mj := polyFrameAt J (planP.comp F)
  have mk := polyFrameAt K (planP.comp F)
  have tj := polyFrameAt J (planP.comp A)
  have tk := polyFrameAt K (planP.comp A)
  have lj := polyEncodeAdd tj sj
  have lk := polyEncodeAdd tk sk
  have servers := combine Bool.or (combine Bool.or
    (combine Bool.or (polyNatEq sj (polyConst (encodeNat 0)))
      (polyNatEq sk (polyConst (encodeNat 0))))
    (polyNotB (polyNatLt tk lj))) (polyNotB (polyNatLt tj lk))
  have machines := combine Bool.or (combine Bool.or (polyNotB (polyNatEq mj mk))
    (polyNatLt lj tk)) (polyNatLt lk tj)
  have h := combine Bool.or (combine Bool.or (polyNotB (polyFrameLt K jobsP))
    (polyNatEq (F.comp F) A)) (combine Bool.and servers machines)
  simp only [Function.comp_def, normalizeNat_eq_encode_decode, decode_encodeNat] at h
  exact h

private theorem polyRow : IsPolyTime fun s => row (firstFrame s) (decodeNat (afterFrame s)) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have J := A.comp NormalizeMachine.isPolyTime_normalizeNat
  have next := polyEncodeAdd A (polyConst (encodeNat 1))
  have jobsP := (F.comp F).comp F
  have keysP := (F.comp A).comp F
  have tot := ((F.comp A).comp A).comp F
  have planP := ((F.comp A).comp A).comp A
  have jjob := polyFrameAt J jobsP
  have w := (jjob.comp A).comp F
  have d := (jjob.comp A).comp A
  have l := polyEncodeAdd (polyFrameAt J (planP.comp A)) (jjob.comp F)
  have b := polyFrameAt J tot
  have b' := polyFrameAt next tot
  have endTest := combine Bool.and (polyFrameCountEq J jobsP)
    (polyNotB (polyNatLt ((F.comp F).comp A) b))
  have hsucc := polyAnyF (P := fun a b => decide (decodeNat a = decodeNat b))
    (polyNatEq F A) next keysP
  have base := combine Bool.and (combine Bool.and (polyFrameLt J jobsP) hsucc)
    (polyNatLt (polyFrameAt J (planP.comp F)) (polyConst (encodeNat 2)))
  have cost := polyNotB (polyNatLt (polyEncodeAdd b' (polyEncodeMul w d))
    (polyEncodeAdd b (polyEncodeMul w (polyEncodeAdd l (polyConst (encodeNat 1))))))
  have pairs := polyAllF (P := pairTest) polyPairTest (polyPack J F) keysP
  have h := combine Bool.or endTest (combine Bool.and
    (combine Bool.and (combine Bool.and base (polyNotB (polyNatLt b' b))) cost) pairs)
  simp only [Function.comp_def, normalizeNat_eq_encode_decode, decode_encodeNat] at h
  exact h

private theorem polyVerify : IsPolyTime fun q : Bits × Bits => check (ctx q.1 q.2) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have U : IsPolyTime unframeBits := polyBlocks _ _ _
  have C := polyPack (F.comp U) (A.comp U)
  have K := (C.comp A).comp F
  have N := polyDecodable_nat
  have input : PolyDecodable Inst := polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod N (polyDecodable_prod N N))) N
  have hz := polyAnyF (P := fun a b => decide (decodeNat a = decodeNat b))
    (polyNatEq F A) (polyConst (encodeNat 0)) K
  have hr := polyAllF (P := fun z p => row z (decodeNat p)) polyRow C K
  have h := combine Bool.and (combine Bool.and (combine Bool.and
    (input _ (C.comp F)) (polyDecodable_list N _ K)) hz) hr
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  change check (ctx (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)))
    (unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w)))) = check (ctx x w)
  rw [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, unframeBits_encode]

open Polynomial in
/-- **TWO PARALLEL MACHINES WITH A SINGLE SERVER, unit processing times, total weighted tardiness
(`P2;S1|p_i=1|Σw_iT_i`) belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem twoMachineSingleServerUnitWeightedTardiness_mem_NP :
    twoMachineSingleServerUnitWeightedTardinessDec ∈ Cslib.Complexity.NP := by
  refine ⟨4 * ((X + 1) * (2 * (X + 1) + 1)) + 2 + (X * (4 * X + 7) + 1), _, polyVerify, ?_⟩
  intro x
  constructor
  · intro h
    unfold twoMachineSingleServerUnitWeightedTardinessDec at h
    cases hx : bitDecode (α := Inst) x with
    | none => simp [hx] at h
    | some i =>
      have hf : TwoMachineSingleServerUnitWeightedTardinessFeasible i := by simpa [hx] using h
      obtain ⟨μ, t, hs, hc, hl⟩ := exists_short_schedule hx hf
      exact ⟨witness i μ t, by simpa using witness_length hx μ t hc hl, complete hx μ t hs hc⟩
  · rintro ⟨w, -, hw⟩
    obtain ⟨i, ks, hi, hk, hz, hr⟩ := (check_spec (ctx x w)).mp hw
    have hf := sound hi hk hz hr
    rw [ctx, firstFrame_delimit] at hi
    simp [twoMachineSingleServerUnitWeightedTardinessDec, hi, hf]

end MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedTardiness
