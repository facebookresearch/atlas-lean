/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.ChainOfFn
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Equal-setup single-server scheduling with a total completion bound belongs to NP

The certificate gives each job a machine, setup start, processing start, completion time, running
sum of completion times and a strictly increasing row label. All fields are binary naturals.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupTotalCompletion

open SingleServerTwoMachinesEqualSetupMakespan
  (SingleServerTwoMachinesEqualSetupMakespanInstance WellFormed IsSingleServerSchedule)
open BitstringEncoding Computability ComplexityTheory
open ComplexityTheory.IsPolyTime (combine)
open KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open StreamScan (polyAppend unframeBits polyBlocks)
open ResourceConstrainedScheduling (polyAddEq size_decodeNat_le blocks_of_decode consec
  zip_all_eq_consec)

private abbrev Input := SingleServerTwoMachinesEqualSetupMakespanInstance
private abbrev Bits := List Bool
private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private abbrev setupStart (a : Row) := a.2.1
private abbrev processStart (a : Row) := a.2.2.1
private abbrev completion (a : Row) := a.2.2.2.1
private abbrev total (a : Row) := a.2.2.2.2.1
private abbrev label (a : Row) := a.2.2.2.2.2
private abbrev pad : Row := (0, 0, 0, 0, 0, 0)

private def jobOK (s K p : ℕ) (a : Row) : Bool :=
  decide (a.1 < 2) && decide (setupStart a + s = processStart a) &&
    decide (processStart a + p = completion a) && !decide (K < total a)

-- The comparisons include empty intervals, even if their endpoint lies inside the other interval.
private def separated (a b c d : ℕ) : Bool :=
  !decide (a < b) || !decide (c < b) || !decide (a < d) || !decide (c < d)

private theorem separated_iff (a b c d : ℕ) :
    separated a b c d = true ↔ Disjoint (Finset.Ico a b) (Finset.Ico c d) := by
  simp [separated, ← Finset.disjoint_coe, Set.Ico_disjoint_Ico, min_le_iff, le_max_iff,
    or_assoc, or_left_comm]

private def compatible (a b : Row) : Bool :=
  decide (label a = label b) ||
    (separated (setupStart a) (processStart a) (setupStart b) (processStart b) &&
      (!decide (a.1 = b.1) ||
        separated (setupStart a) (completion a) (setupStart b) (completion b)))

private def follows (a b : Row) : Bool :=
  decide (label a < label b) && decide (total a + completion b = total b)

private theorem jobOK_iff (s K p : ℕ) (a : Row) :
    jobOK s K p a = true ↔
      a.1 < 2 ∧ setupStart a + s = processStart a ∧
        processStart a + p = completion a ∧ total a ≤ K := by
  simp [jobOK, and_assoc]

private theorem follows_iff (a b : Row) :
    follows a b = true ↔ label a < label b ∧ total a + completion b = total b := by
  simp [follows]

private theorem compatible_iff (a b : Row) :
    compatible a b = true ↔ label a = label b ∨
      (Disjoint (Finset.Ico (setupStart a) (processStart a))
        (Finset.Ico (setupStart b) (processStart b)) ∧
      (a.1 ≠ b.1 ∨ Disjoint (Finset.Ico (setupStart a) (completion a))
        (Finset.Ico (setupStart b) (completion b)))) := by
  simp [compatible, separated_iff]

private abbrev tail2 (b : Bits) := afterFrame (afterFrame b)
private abbrev tail3 (b : Bits) := afterFrame (tail2 b)
private abbrev tail4 (b : Bits) := afterFrame (tail3 b)
private abbrev tail5 (b : Bits) := afterFrame (tail4 b)

private def readRow (b : Bits) : Row :=
  (decodeNat (firstFrame b), decodeNat (firstFrame (afterFrame b)),
    decodeNat (firstFrame (tail2 b)), decodeNat (firstFrame (tail3 b)),
    decodeNat (firstFrame (tail4 b)), decodeNat (tail5 b))

private def jobRaw (x p b : Bits) : Bool :=
  jobOK (decodeNat (firstFrame x)) (decodeNat (tail2 x)) (decodeNat p) (readRow b)

private def stepRaw (_ a b : Bits) : Bool := b.isEmpty || follows (readRow a) (readRow b)

private def pairRaw (a b : Bits) : Bool := compatible (readRow a) (readRow b)

private def checkRaw (x w : Bits) : Bool :=
  all2 jobRaw x (firstFrame (afterFrame x)) w &&
    all2 stepRaw [] (delimit [] ++ w) (w ++ delimit []) &&
    allF (fun rows a => allF pairRaw a rows) w w

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Input) q.1).isSome && (bitDecode (α := List Row) q.2).isSome && checkRaw q.1 q.2

private theorem readRow_eq {b : Bits} {a : Row} (h : bitDecode b = some a) : readRow b = a := by
  obtain ⟨m, t, u, c, v, j⟩ := a
  obtain ⟨hm, h₁⟩ := decode_pair_fields h
  obtain ⟨ht, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hu, h₃⟩ := decode_pair_fields h₂
  obtain ⟨hc, h₄⟩ := decode_pair_fields h₃
  obtain ⟨hv, hj⟩ := decode_pair_fields h₄
  simp only [readRow, Option.some.inj hm, Option.some.inj ht, Option.some.inj hu,
    Option.some.inj hc, Option.some.inj hv, Option.some.inj hj]

private theorem chain_eq {bs : List Bits} {rs : List Row}
    (h : List.Forall₂ (fun b r => bitDecode b = some r) bs rs) (a : Bits) :
    consec (stepRaw []) a bs = true ↔
      (readRow a :: rs).IsChain (fun r s => follows r s = true) := by
  induction h generalizing a with
  | nil => simp [consec, stepRaw]
  | @cons b r bs rs hb _ ih =>
    have he : b.isEmpty = false := by
      cases b with
      | nil => cases (show none = some r from hb)
      | cons => rfl
    simp [consec, stepRaw, he, ih, readRow_eq hb, List.isChain_cons_cons]

private theorem chain_decode {w : Bits} {rs : List Row} (hw : bitDecode w = some rs) :
    all2 stepRaw [] (delimit [] ++ w) (w ++ delimit []) = true ↔
      (pad :: rs).IsChain (fun a b => follows a b = true) := by
  obtain ⟨bs, rfl, hb⟩ := blocks_of_decode hw
  have h := all2_frames stepRaw [] ([] :: bs) (bs ++ [[]])
  rw [zip_all_eq_consec] at h
  have he := chain_eq hb []
  have h' : all2 stepRaw [] (delimit [] ++ (bs.map delimit).flatten)
      ((bs.map delimit).flatten ++ delimit []) = consec (stepRaw []) [] bs := by
    simpa using h
  rwa [h']

private theorem checkRaw_iff {x w : Bits} {i : Input} {rs : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rs) :
    checkRaw x w = true ↔
      (i.2.1.length = rs.length ∧ (i.2.1.zip rs).all (fun (p, a) => jobOK i.1 i.2.2 p a) = true) ∧
      (pad :: rs).IsChain (fun a b => follows a b = true) ∧
      ∀ a ∈ rs, ∀ b ∈ rs, compatible a b = true := by
  obtain ⟨hs, hi⟩ := decode_pair_fields hx
  obtain ⟨hp, hK⟩ := decode_pair_fields hi
  have hj := all2_decode (P := jobRaw) (Q := jobOK i.1 i.2.2) (c := x) hp hw
    (fun p b n a hn ha => by
      rw [jobRaw, Option.some.inj hs, Option.some.inj hK, Option.some.inj hn, readRow_eq ha])
  have hpair := allF_decode (P := fun rows a => allF pairRaw a rows)
    (c := w) (Q := fun a => rs.all (compatible a)) hw (fun a r ha =>
      allF_decode hw (fun b s hb => by rw [pairRaw, readRow_eq ha, readRow_eq hb]))
  simp [checkRaw, hj, chain_decode hw, hpair, List.all_eq_true, and_assoc]

private theorem polyJob : IsPolyTime fun b =>
    jobRaw (firstFrame b) (firstFrame (afterFrame b)) (tail2 b) := by
  have x := polyFirstFrame
  have r := polyAfterFrame.comp polyAfterFrame
  have t := r.comp polyAfterFrame
  have u := t.comp polyAfterFrame
  have c := u.comp polyAfterFrame
  have v := c.comp polyAfterFrame
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatLt (r.comp polyFirstFrame) (polyConst [false, true]))
    (polyAddEq (t.comp polyFirstFrame) (x.comp polyFirstFrame) (u.comp polyFirstFrame)))
    (polyAddEq (u.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame)
      (c.comp polyFirstFrame)))
    (polyNotB (polyNatLt (x.comp r) (v.comp polyFirstFrame)))

private theorem polyStep : IsPolyTime fun b =>
    stepRaw (firstFrame b) (firstFrame (afterFrame b)) (tail2 b) := by
  have after := polyAfterFrame
  have a := after.comp polyFirstFrame
  have b := after.comp after
  have completionBits := (b.comp after).comp polyFirstFrame
  have totalBits := (b.comp b).comp polyFirstFrame
  have labelBits := (b.comp b).comp after
  exact combine Bool.or (b.comp polyIsEmpty) (combine Bool.and
    (polyNatLt (a.comp labelBits) (b.comp labelBits))
    (polyAddEq (a.comp totalBits) (b.comp completionBits) (b.comp totalBits)))

private theorem polySeparated {a b c d : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) (hd : IsPolyTime d) : IsPolyTime fun x =>
    separated (decodeNat (a x)) (decodeNat (b x)) (decodeNat (c x)) (decodeNat (d x)) :=
  combine Bool.or (combine Bool.or (combine Bool.or (polyNotB (polyNatLt ha hb))
    (polyNotB (polyNatLt hc hb))) (polyNotB (polyNatLt ha hd))) (polyNotB (polyNatLt hc hd))

private theorem polyPair : IsPolyTime fun b => pairRaw (firstFrame b) (afterFrame b) := by
  have a := polyFirstFrame
  have b := polyAfterFrame
  have t := b.comp a
  have r := b.comp b
  have u := r.comp a
  have c := (r.comp b).comp a
  have j := (r.comp r).comp b
  exact combine Bool.or (polyNatEq (a.comp j) (b.comp j)) (combine Bool.and
    (polySeparated (a.comp t) (a.comp u) (b.comp t) (b.comp u))
    (combine Bool.or (polyNotB (polyNatEq (a.comp a) (b.comp a)))
      (polySeparated (a.comp t) (a.comp c) (b.comp t) (b.comp c))))

private theorem polyCheckRaw {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => checkRaw (x s) (w s) := by
  have pairs := polyAllF (P := pairRaw) polyPair polyAfterFrame polyFirstFrame
  exact combine Bool.and (combine Bool.and
    (polyAll2 polyJob hx ((hx.comp polyAfterFrame).comp polyFirstFrame) hw)
    (polyAll2 polyStep (polyConst []) (polyPack (polyConst []) hw)
      (polyAppend hw (polyConst (delimit [])))))
    (polyAllF (P := fun rows a => allF pairRaw a rows) pairs hw hw)

private theorem polyVerify : IsPolyTime verify := by
  have nat := polyDecodable_nat
  have input : PolyDecodable Input := polyDecodable_prod nat
    (polyDecodable_prod (polyDecodable_list nat) nat)
  have row : PolyDecodable Row := polyDecodable_prod nat (polyDecodable_prod nat
    (polyDecodable_prod nat (polyDecodable_prod nat (polyDecodable_prod nat nat))))
  have unpack : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp unpack
  have w := polyAfterFrame.comp unpack
  refine polyFromRaw (combine Bool.and (combine Bool.and (input _ x)
    (polyDecodable_list row _ w)) (polyCheckRaw x w)) ?_
  rintro ⟨a, b⟩
  simp [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl,
    StreamScan.unframeBits_encode, verify]

private abbrev padded {n : ℕ} (f : Fin n → Row) : Fin (n + 1) → Row := Fin.cons pad f

private theorem indexed_checks {i : Input} (f : Fin i.2.1.length → Row) :
    ((i.2.1.zip (List.ofFn f)).all (fun (p, a) => jobOK i.1 i.2.2 p a) = true) ∧
      (pad :: List.ofFn f).IsChain (fun a b => follows a b = true) ∧
      (∀ a ∈ List.ofFn f, ∀ b ∈ List.ofFn f, compatible a b = true) ↔
    (∀ j, jobOK i.1 i.2.2 (i.2.1.get j) (f j) = true) ∧
      (∀ j, follows (padded f j.castSucc) (f j) = true) ∧
      ∀ j k, compatible (f j) (f k) = true := by
  have hz : i.2.1.zip (List.ofFn f) = List.ofFn (fun j => (i.2.1.get j, f j)) := by
    apply List.ext_getElem <;> simp
  have chain : (pad :: List.ofFn f).IsChain (fun a b => follows a b = true) ↔
      ∀ j, follows (padded f j.castSucc) (f j) = true := by
    rw [← List.ofFn_cons, List.isChain_ofFn]
    constructor
    · intro h j
      have step : follows (padded f j.castSucc) (padded f j.succ) = true := h j.val j.succ.isLt
      simpa only [padded, Fin.cons_succ] using step
    · intro h j hj
      let k : Fin i.2.1.length := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      change follows (padded f k.castSucc) (padded f k.succ) = true
      simpa only [padded, Fin.cons_succ] using h k
  simp [hz, chain, List.all_eq_true, List.mem_ofFn]

private theorem sound {i : Input} (f : Fin i.2.1.length → Row)
    (jobs : ∀ j, jobOK i.1 i.2.2 (i.2.1.get j) (f j) = true)
    (steps : ∀ j, follows (padded f j.castSucc) (f j) = true)
    (pairs : ∀ j k, compatible (f j) (f k) = true) :
    SingleServerTwoMachinesEqualSetupTotalCompletionFeasible i := by
  simp only [jobOK_iff] at jobs
  simp only [follows_iff] at steps
  simp only [compatible_iff] at pairs
  let g := padded f
  let c := fun j => completion (f j)
  have inc : StrictMono (label ∘ g) := Fin.strictMono_iff_lt_succ.mpr fun j => by
    simpa only [Function.comp_apply, g, padded, Fin.cons_succ] using (steps j).1
  have cost (j : Fin (i.2.1.length + 1)) : total (g j) = Fin.partialSum c j := by
    induction j using Fin.induction with
    | zero => simp [g]
    | succ j ih =>
      rw [Fin.partialSum_succ, ← ih]
      simpa only [g, padded, Fin.cons_succ, c] using (steps j).2.symm
  have nonDiagonal {j k : Fin i.2.1.length} (h : j ≠ k) : label (f j) ≠ label (f k) := by
    intro he
    have hh : j.succ = k.succ := inc.injective (by simpa [g] using he)
    exact h (Fin.ext (by simpa using congrArg Fin.val hh))
  have pair {j k} (h : j ≠ k) := (pairs j k).resolve_left (nonDiagonal h)
  have ends (j) : setupStart (f j) + i.1 = processStart (f j) := (jobs j).2.1
  have finishes (j) : setupStart (f j) + i.1 + i.2.1.get j = completion (f j) :=
    congrArg (· + i.2.1.get j) (ends j) |>.trans (jobs j).2.2.1
  refine ⟨fun j => ⟨(f j).1, (jobs j).1⟩, setupStart ∘ f, ⟨?_, ?_⟩, ?_⟩
  · intro j k h
    simpa only [Function.comp_apply, ends] using (pair h).1
  · intro j k h he
    have hm := congrArg Fin.val he
    simpa only [Function.comp_apply, finishes] using (pair h).2.resolve_left (fun hne => hne hm)
  · have hb (j : Fin (i.2.1.length + 1)) : total (g j) ≤ i.2.2 := by
      cases j using Fin.cases with
      | zero => exact Nat.zero_le _
      | succ j => exact (jobs j).2.2.2
    have h := hb (Fin.last i.2.1.length)
    rw [cost, Fin.partialSum, Fin.val_last, List.take_of_length_le (by simp), Fin.sum_ofFn] at h
    simpa only [c, Function.comp_apply, finishes] using h

private theorem complete {x : Bits} {i : Input} (hx : bitDecode x = some i)
    (h : SingleServerTwoMachinesEqualSetupTotalCompletionFeasible i) :
    ∃ w : Bits, w.length ≤ x.length * (22 * (x.length + 1) + 11) ∧ verify (x, w) = true := by
  obtain ⟨μ, t, ⟨server, machine⟩, bound⟩ := h
  let c := fun j => t j + i.1 + i.2.1.get j
  let f : Fin i.2.1.length → Row := fun j =>
    (μ j, t j, t j + i.1, c j, Fin.partialSum c j.succ, j.val + 1)
  let w := bitEncode (List.ofFn f)
  have ht (j : Fin i.2.1.length) : Fin.partialSum c j.succ ≤ i.2.2 := by
    have hle := (List.take_sublist j.succ.val (List.ofFn c)).sum_le_sum (fun _ _ => Nat.zero_le _)
    rw [Fin.sum_ofFn] at hle
    exact hle.trans bound
  refine ⟨w, ?_, ?_⟩
  · have hn := decoded_middle_list_length_le hx
    have hk : i.2.2.size ≤ x.length + 1 := by
      have he : decodeNat (tail2 x) = i.2.2 :=
        Option.some.inj (decode_pair_fields (decode_pair_fields hx).2).2
      rw [← he]
      exact (size_decodeNat_le _).trans (Nat.add_le_add_right
        ((length_afterFrame_le (afterFrame x)).trans (length_afterFrame_le x)) 1)
    change (((List.ofFn f).map bitEncode).map delimit).flatten.length ≤ _
    simp only [List.length_flatten, List.map_map]
    apply (List.sum_le_length_nsmul _ (22 * (x.length + 1) + 11) ?_).trans
      (by simpa using Nat.mul_le_mul_right (22 * (x.length + 1) + 11) hn)
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    have hK {u : ℕ} (hu : u ≤ i.2.2) := (Nat.size_le_size hu).trans hk
    have hc : c j ≤ i.2.2 := by have := ht j; rw [Fin.partialSum_succ] at this; omega
    have h₁ := hK (u := t j) (by dsimp [c] at hc; omega)
    have h₂ := hK (u := t j + i.1) (by dsimp [c] at hc; omega)
    have h₃ := hK hc
    have h₄ := hK (ht j)
    have h₅ : (j.val + 1).size ≤ x.length + 1 :=
      (Nat.size_le.mpr ((show j.val + 1 ≤ x.length from j.isLt.trans_le hn).trans_lt
        Nat.lt_two_pow_self)).trans (Nat.le_succ _)
    have h₀ : (μ j).val.size ≤ x.length + 1 :=
      (Nat.size_le_size (Nat.le_of_lt_succ (μ j).isLt)).trans (by simp)
    change (delimit (delimit (bitEncode (μ j).val) ++ (delimit (bitEncode (t j)) ++
      (delimit (bitEncode (t j + i.1)) ++ (delimit (bitEncode (c j)) ++
        (delimit (bitEncode (Fin.partialSum c j.succ)) ++ bitEncode (j.val + 1))))))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  · have hw : bitDecode w = some (List.ofFn f) := bitDecode_bitEncode _
    rw [verify, hx, hw]
    simp only [Option.isSome_some, Bool.true_and]
    refine (checkRaw_iff hx hw).2 (let hchecks := (indexed_checks f).2 ?_;
      ⟨⟨by simp, hchecks.1⟩, hchecks.2⟩)
    refine ⟨fun j => (jobOK_iff _ _ _ _).2 ⟨(μ j).isLt, rfl, rfl, ht j⟩, ?_, ?_⟩
    · have prev (j : Fin (i.2.1.length + 1)) :
          total (padded f j) = Fin.partialSum c j ∧ label (padded f j) = j.val := by
        cases j using Fin.cases with
        | zero => simp
        | succ k => exact ⟨rfl, rfl⟩
      intro j
      apply (follows_iff _ _).2
      change label (padded f j.castSucc) < j.val + 1 ∧
        total (padded f j.castSucc) + c j = Fin.partialSum c j.succ
      rw [(prev j.castSucc).1, (prev j.castSucc).2, Fin.partialSum_succ]
      exact ⟨Nat.lt_succ_self _, rfl⟩
    · intro j k
      apply (compatible_iff _ _).2
      by_cases hj : j = k
      · exact Or.inl (congrArg (label ∘ f) hj)
      refine Or.inr ⟨server j k hj, or_iff_not_imp_left.mpr (fun he => ?_)⟩
      exact machine j k hj (Fin.ext (not_not.mp he))

/-- **TWO PARALLEL MACHINES WITH A SINGLE SERVER, equal setups, total completion time
(`P2;S1|s_i=s|ΣC_i`) belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem singleServerTwoMachinesEqualSetupTotalCompletion_mem_NP :
    singleServerTwoMachinesEqualSetupTotalCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  open Polynomial in
    refine ⟨X * (C 22 * (X + 1) + C 11), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [singleServerTwoMachinesEqualSetupTotalCompletionDec, hx, verify]
  | some i =>
    simp only [singleServerTwoMachinesEqualSetupTotalCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨_, h⟩
      obtain ⟨w, hlen, hv⟩ := complete hx h
      exact ⟨w, by simpa using hlen, hv⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at hv
      | some rs =>
        have hr : checkRaw x w = true := by simpa [verify, hx, hw] using hv
        obtain ⟨⟨hn, jobs⟩, steps, pairs⟩ := (checkRaw_iff hx hw).mp hr
        obtain ⟨f, rfl⟩ : ∃ f : Fin i.2.1.length → Row, rs = List.ofFn f := by
          refine ⟨fun j => rs.get (j.cast hn), ?_⟩
          exact List.ext_getElem (by simpa using hn.symm) (by intros; simp)
        obtain ⟨jobs, steps, pairs⟩ := (indexed_checks f).mp ⟨jobs, steps, pairs⟩
        exact ⟨trivial, sound f jobs steps pairs⟩

end MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupTotalCompletion
