/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BoundedParallelBatchingMaxLatenessDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.Fintype.EquivFin

/-!
# Bounded parallel batching with maximum lateness belongs to NP

`boundedParallelBatchingMaxLateness_mem_NP` uses a list of job indices, start times and slots.
Jobs with equal start times form a batch. Distinct slots within each batch certify capacity.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingMaxLateness

open BoundedParallelBatchingReleaseCompletion
  (BoundedParallelBatchingReleaseCompletionInstance numJobs proc batchLength completion)
open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

section Helpers

private abbrev Inst := BoundedParallelBatchingReleaseCompletionInstance
private abbrev Row := ℕ × ℕ × ℕ
private abbrev Bits := List Bool

private def Has (rs : List Row) (j : ℕ) := ∃ a ∈ rs, a.1 = j

private def Compatible (a b : Row) (p d k : ℕ) : Prop :=
  (a.2.1 < b.2.1 → a.2.1 + p ≤ b.2.1) ∧
  (a.2.1 = b.2.1 → a.2.1 + p ≤ d + k ∧ (a.2.2 = b.2.2 → a.1 = b.1))

private def Valid (i : Inst) (rs : List Row) : Prop :=
  0 < i.1 ∧ i.1 < numJobs i ∧ Has rs 0 ∧
  ∀ a ∈ rs, ∃ ha : a.1 < numJobs i,
    0 < proc i ⟨a.1, ha⟩ ∧ a.2.2 < i.1 ∧
    (a.1 + 1 < numJobs i → Has rs (a.1 + 1)) ∧
    ∀ b ∈ rs, ∃ hb : b.1 < numJobs i,
      Compatible a b (proc i ⟨a.1, ha⟩) (dueDate i ⟨b.1, hb⟩) i.2.2

private theorem sound {i : Inst} {rs : List Row} (h : Valid i rs) :
    WellFormed i ∧ BoundedParallelBatchingMaxLatenessFeasible i := by
  obtain ⟨hp, hn, hz, hr⟩ := h
  have cover (j : ℕ) (hj : j < numJobs i) : Has rs j := by
    induction j with
    | zero => exact hz
    | succ j ih =>
      obtain ⟨a, ha, rfl⟩ := ih (by omega)
      exact (hr a ha).choose_spec.2.2.1 hj
  choose r mem idx using fun j : Fin (numJobs i) => cover j.val j.isLt
  have pos (j : Fin (numJobs i)) : 0 < proc i j := by
    obtain ⟨hj, hpos, -⟩ := hr _ (mem j)
    rwa [show (⟨(r j).1, hj⟩ : Fin (numJobs i)) = j from Fin.ext (idx j)] at hpos
  have pair (j l : Fin (numJobs i)) :
      Compatible (r j) (r l) (proc i j) (dueDate i l) i.2.2 := by
    obtain ⟨hj, -, -, -, ht⟩ := hr _ (mem j)
    obtain ⟨hl, hc⟩ := ht _ (mem l)
    rwa [show (⟨(r j).1, hj⟩ : Fin (numJobs i)) = j from Fin.ext (idx j),
      show (⟨(r l).1, hl⟩ : Fin (numJobs i)) = l from Fin.ext (idx l)] at hc
  let B := fun j => (r j).2.1
  refine ⟨⟨hp, hn, ?_⟩, B, id, ?_, ?_, ?_⟩
  · intro job hj
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
    exact pos j
  · intro j l hjl
    change B j + batchLength (proc i) B (B j) ≤ B l
    obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_sup
      (s := Finset.univ.filter fun u => B u = B j)
      ⟨j, by simp⟩ (proc i)
    have he := (Finset.mem_filter.mp hu).2
    unfold batchLength
    rw [heq, ← he]
    exact (pair u l).1 (he.trans_lt hjl)
  · intro k
    let s := Finset.univ.filter fun j => B j = k
    let slot : s → Fin i.1 := fun j => ⟨(r j).2.2, (hr _ (mem j)).choose_spec.2.1⟩
    have inj : Function.Injective slot := by
      intro j l he
      have eq := ((Finset.mem_filter.mp j.property).2).trans
        (Finset.mem_filter.mp l.property).2.symm
      exact Subtype.ext (Fin.ext ((idx j).symm.trans
        (((pair j l).2 eq).2 (congrArg Fin.val he) |>.trans (idx l))))
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective slot inj
  · intro j
    change B j + batchLength (proc i) B (B j) ≤ _
    obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_sup
      (s := Finset.univ.filter fun u => B u = B j)
      ⟨j, by simp⟩ (proc i)
    have he := (Finset.mem_filter.mp hu).2
    unfold batchLength
    rw [heq, ← he]
    exact ((pair u j).2 he).1

private def plus (a b : Bits) : Bits := encodeNat (decodeNat a + decodeNat b)

private theorem polyPlus {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => plus (a s) (b s) := by
  have h := (polyPack ha (hb.comp polyDelimit)).comp
    (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame)
  convert h using 1
  funext s
  have hd : bitDecode (α := List ℕ) (delimit (a s) ++ delimit (b s)) =
      some [decodeNat (a s), decodeNat (b s)] := by
    simpa using (show bitDecode (α := List ℕ) ([a s, b s].map delimit).flatten =
      some [decodeNat (a s), decodeNat (b s)] by
        rw [decode_list_nat, undelimitBlocks_flatten_delimit]
        rfl)
  simp [Function.comp_def, Partition.reduceToSubsetSum, hd, Cslib.Complexity.Karp.encodeSS, plus]

private def occurs (j w : Bits) : Bool :=
  anyF (fun n a => decide (decodeNat (firstFrame a) = decodeNat n)) j w

private def jobs (x : Bits) := firstFrame (afterFrame x)
private def bound (x : Bits) := afterFrame (afterFrame x)
private def start (a : Bits) := firstFrame (afterFrame a)
private def slot (a : Bits) := afterFrame (afterFrame a)
private def job (x a : Bits) := frameAt (firstFrame a) (jobs x)

-- The context holds the instance and the first row.
private def pairRaw (c b : Bits) : Bool :=
  let x := firstFrame c
  let a := afterFrame c
  let e := plus (start a) (firstFrame (job x a))
  let d := plus (afterFrame (job x b)) (bound x)
  frameLt (firstFrame b) (jobs x) &&
    ((!decide (decodeNat (start a) < decodeNat (start b)) ||
      !decide (decodeNat (start b) < decodeNat e)) &&
    (!decide (decodeNat (start a) = decodeNat (start b)) ||
      (!decide (decodeNat d < decodeNat e) &&
        (!decide (decodeNat (slot a) = decodeNat (slot b)) ||
          decide (decodeNat (firstFrame a) = decodeNat (firstFrame b))))))

private def rowRaw (c a : Bits) : Bool :=
  let x := firstFrame c
  let w := afterFrame c
  let next := plus (firstFrame a) (encodeNat 1)
  frameLt (firstFrame a) (jobs x) &&
    (!((firstFrame (job x a)).isEmpty) &&
    (decide (decodeNat (slot a) < decodeNat (firstFrame x)) &&
    ((!frameLt next (jobs x) || occurs next w) &&
      allF pairRaw (delimit x ++ a) w)))

private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  ((bitDecode (α := Inst) x).isSome && (bitDecode (α := List Row) w).isSome) &&
    (!(firstFrame x).isEmpty && (frameLt (firstFrame x) (jobs x) &&
      (occurs (encodeNat 0) w && allF rowRaw (delimit x ++ w) w)))

private theorem polyOccurs {j w : Bits → Bits} (hj : IsPolyTime j) (hw : IsPolyTime w) :
    IsPolyTime fun s => occurs (j s) (w s) :=
  polyAnyF (P := fun n a => decide (decodeNat (firstFrame a) = decodeNat n))
    (polyNatEq (polyAfterFrame.comp polyFirstFrame) polyFirstFrame) hj hw

private theorem polyJob {x a : Bits → Bits} (hx : IsPolyTime x) (ha : IsPolyTime a) :
    IsPolyTime fun s => job (x s) (a s) :=
  polyFrameAt (ha.comp polyFirstFrame) ((hx.comp polyAfterFrame).comp polyFirstFrame)

private theorem polyPairRaw :
    IsPolyTime fun s => pairRaw (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have x := f.comp f
  have a := f.comp g
  have sa := (a.comp g).comp f
  have sb := (g.comp g).comp f
  have e := polyPlus sa ((polyJob x a).comp f)
  have d := polyPlus ((polyJob x g).comp g) ((x.comp g).comp g)
  exact combine Bool.and (polyFrameLt (g.comp f) ((x.comp g).comp f))
    (combine Bool.and
      (combine Bool.or (polyNotB (polyNatLt sa sb)) (polyNotB (polyNatLt sb e)))
      (combine Bool.or (polyNotB (polyNatEq sa sb))
        (combine Bool.and (polyNotB (polyNatLt d e))
          (combine Bool.or (polyNotB (polyNatEq ((a.comp g).comp g) ((g.comp g).comp g)))
            (polyNatEq (a.comp f) (g.comp f))))))

private theorem polyRowRaw :
    IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have x := f.comp f
  have w := f.comp g
  have js := (x.comp g).comp f
  have next := polyPlus (g.comp f) (polyConst (encodeNat 1))
  exact combine Bool.and (polyFrameLt (g.comp f) js)
    (combine Bool.and (polyNotB (((polyJob x g).comp f).comp polyIsEmpty))
      (combine Bool.and (polyNatLt ((g.comp g).comp g) (x.comp f))
        (combine Bool.and (combine Bool.or (polyNotB (polyFrameLt next js)) (polyOccurs next w))
          (polyAllF polyPairRaw (polyPack x g) w))))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have w := polyAfterFrame.comp hu
  have n := polyDecodable_nat
  have hi : PolyDecodable Inst :=
    polyDecodable_prod n (polyDecodable_prod (polyDecodable_list (polyDecodable_prod n n)) n)
  have hr : PolyDecodable (List Row) :=
    polyDecodable_list (polyDecodable_prod n (polyDecodable_prod n n))
  have b := x.comp polyFirstFrame
  have h := combine Bool.and (combine Bool.and (hi _ x) (hr _ w))
    (combine Bool.and (polyNotB (b.comp polyIsEmpty))
      (combine Bool.and (polyFrameLt b ((x.comp polyAfterFrame).comp polyFirstFrame))
        (combine Bool.and (polyOccurs (polyConst (encodeNat 0)) w)
          (polyAllF polyRowRaw (polyPack x w) w))))
  refine polyFromRaw h fun q => ?_
  obtain ⟨u, v⟩ := q
  have he : bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify, jobs]

variable {x w a b : List Bool} {i : BoundedParallelBatchingReleaseCompletionInstance}
  {rs : List (ℕ × ℕ × ℕ)} {r t : ℕ × ℕ × ℕ}

private theorem natVal {z : Bits} {n : ℕ} (h : bitDecode z = some n) : decodeNat z = n :=
  Option.some.inj h

private theorem fields (hx : bitDecode x = some i) :
    decodeNat (firstFrame x) = i.1 ∧ bitDecode (jobs x) = some i.2.1 ∧
      decodeNat (bound x) = i.2.2 := by
  obtain ⟨hb, hs⟩ := decode_pair_fields hx
  obtain ⟨hj, hk⟩ := decode_pair_fields hs
  exact ⟨natVal hb, hj, natVal hk⟩

private theorem rowFields (ha : bitDecode a = some r) :
    decodeNat (firstFrame a) = r.1 ∧ decodeNat (start a) = r.2.1 ∧
      decodeNat (slot a) = r.2.2 := by
  obtain ⟨hj, hs⟩ := decode_pair_fields ha
  obtain ⟨hu, hv⟩ := decode_pair_fields hs
  exact ⟨natVal hj, natVal hu, natVal hv⟩

private theorem jobFields (hx : bitDecode x = some i) (ha : bitDecode a = some r)
    (h : r.1 < numJobs i) :
    decodeNat (firstFrame (job x a)) = proc i ⟨r.1, h⟩ ∧
    decodeNat (afterFrame (job x a)) = dueDate i ⟨r.1, h⟩ := by
  have he := (rowFields ha).1
  have hj := frameAt_decode (fields hx).2.1 (j := firstFrame a) (by rw [he]; exact h)
  simp only [he] at hj
  obtain ⟨hp, hd⟩ := decode_pair_fields hj
  exact ⟨natVal hp, natVal hd⟩

private theorem occurs_iff (hw : bitDecode w = some rs) (j : Bits) :
    occurs j w = true ↔ Has rs (decodeNat j) := by
  unfold occurs
  rw [anyF_decode (Q := fun r => decide (r.1 = decodeNat j)) hw
    (fun _ _ ha => by rw [(rowFields ha).1])]
  simp [Has]

private theorem allRows {P : Bits → Bits → Bool} {c : Bits} (hw : bitDecode w = some rs)
    (Q : Row → Prop) (h : ∀ z r, bitDecode z = some r → (P c z = true ↔ Q r)) :
    allF P c w = true ↔ ∀ r ∈ rs, Q r := by
  classical
  rw [allF_decode (Q := fun r => decide (Q r)) hw
    (fun z r hz => by rw [Bool.eq_iff_iff, decide_eq_true_eq, h z r hz])]
  simp

private theorem pair_iff (hx : bitDecode x = some i) (ha : bitDecode a = some r)
    (hr : r.1 < numJobs i) (hb : bitDecode b = some t) :
    pairRaw (delimit x ++ a) b = true ↔ ∃ ht : t.1 < numJobs i,
      Compatible r t (proc i ⟨r.1, hr⟩) (dueDate i ⟨t.1, ht⟩) i.2.2 := by
  obtain ⟨bt, bs, bv⟩ := rowFields hb
  obtain ⟨ar, sa, av⟩ := rowFields ha
  obtain ⟨-, hj, hk⟩ := fields hx
  simp only [pairRaw, firstFrame_delimit, afterFrame_delimit, frameLt_decode hj, bt,
    Bool.and_eq_true, decide_eq_true_eq]
  by_cases ht : t.1 < numJobs i
  · simp [plus, (jobFields hx ha hr).1, (jobFields hx hb ht).2, hk, sa, bs, av, bv,
      ar, Compatible, numJobs, show t.1 < i.2.1.length from ht, imp_iff_not_or]
  · simp [numJobs] at ht
    simp [numJobs, ht]

private theorem row_iff (hx : bitDecode x = some i) (hw : bitDecode w = some rs)
    (ha : bitDecode a = some r) :
    rowRaw (delimit x ++ w) a = true ↔ ∃ hr : r.1 < numJobs i,
      0 < proc i ⟨r.1, hr⟩ ∧ r.2.2 < i.1 ∧
      (r.1 + 1 < numJobs i → Has rs (r.1 + 1)) ∧
      ∀ t ∈ rs, ∃ ht : t.1 < numJobs i,
        Compatible r t (proc i ⟨r.1, hr⟩) (dueDate i ⟨t.1, ht⟩) i.2.2 := by
  obtain ⟨hj, -, hv⟩ := rowFields ha
  obtain ⟨hc, hd, -⟩ := fields hx
  simp only [rowRaw, firstFrame_delimit, afterFrame_delimit, frameLt_decode hd, hj,
    Bool.and_eq_true, decide_eq_true_eq]
  by_cases hr : r.1 < numJobs i
  · rw [allRows (P := pairRaw) (c := delimit x ++ a) hw _ (fun _ _ hb => pair_iff hx ha hr hb)]
    have hp := (jobFields hx ha hr).1
    simp [occurs_iff hw, plus, hj, hv, hc, numJobs, show r.1 < i.2.1.length from hr,
      ← decodeNat_eq_zero_iff, hp, Nat.pos_iff_ne_zero, imp_iff_not_or]
  · simp [numJobs] at hr
    simp [numJobs, hr]

private theorem verify_iff (hx : bitDecode x = some i) (hw : bitDecode w = some rs) :
    verify (x, w) = true ↔ Valid i rs := by
  obtain ⟨hc, hj, -⟩ := fields hx
  unfold verify
  simp only [Bool.and_eq_true]
  rw [allRows (P := rowRaw) (c := delimit x ++ w) hw _ (fun _ _ ha => row_iff hx hw ha)]
  simp [hx, hw, Valid, occurs_iff hw, frameLt_decode hj, ← decodeNat_eq_zero_iff,
    hc, Nat.pos_iff_ne_zero, numJobs]

private theorem sizeBound {u : Bits} {m : ℕ} (hu : bitDecode u = some m) :
    m.size ≤ u.length + 1 := by
  rw [← natVal hu, ← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le u

private theorem deadlineBound (hx : bitDecode x = some i) (j : Fin (numJobs i)) :
    (dueDate i j + i.2.2).size ≤ x.length + 2 := by
  obtain ⟨p, s, rfl, -, hs⟩ := decoded_pair_parts hx
  obtain ⟨q, k, rfl, hq, hk⟩ := decoded_pair_parts hs
  have sum := sum_le_of_decode (fun z : ℕ × ℕ => z.2.size - 1) (by
    intro u z hz
    obtain ⟨v, w, rfl, -, hw⟩ := decoded_pair_parts hz
    have := sizeBound hw
    simp only [List.length_append]
    omega) hq
  have hd : (dueDate i j).size - 1 ≤ q.length := by
    refine le_trans ?_ sum
    apply List.single_le_sum (fun _ _ => Nat.zero_le _)
    exact List.mem_map.mpr ⟨_, List.get_mem i.2.1 j, rfl⟩
  have hl := sizeBound hk
  generalize he : (delimit p ++ (delimit q ++ k)).length = n
  simp only [List.length_append, length_delimit] at he
  have hd' : dueDate i j < 2 ^ (n + 1) := Nat.size_le.mp (by omega)
  have hk' : i.2.2 < 2 ^ (n + 1) := Nat.size_le.mp (hl.trans (by omega))
  apply Nat.size_le.mpr
  rw [pow_succ]
  omega

private theorem lengthBound (rs : List Row) (n : ℕ)
    (h : ∀ r ∈ rs, r.1.size ≤ n ∧ r.2.1.size ≤ n + 2 ∧ r.2.2.size ≤ n) :
    (bitEncode rs).length ≤ rs.length * (10 * n + 13) := by
  induction rs with
  | nil => change 0 ≤ _; exact Nat.zero_le _
  | cons r rs ih =>
    obtain ⟨hj, ht, hs⟩ := h r (by simp)
    have hr := ih (fun a ha => h a (by simp [ha]))
    change (delimit (delimit (bitEncode r.1) ++ bitEncode r.2) ++ bitEncode rs).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length, List.length_cons, Nat.add_mul]
    omega

private theorem complete (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : BoundedParallelBatchingMaxLatenessFeasible i) :
    ∃ rs : List Row, (bitEncode rs).length ≤ x.length * (10 * x.length + 13) ∧ Valid i rs := by
  classical
  obtain ⟨B, S, seq, cap, due⟩ := hf
  let group := fun k => Finset.univ.filter fun j => B j = k
  let rank := fun k => Fintype.equivFin ↥(group k)
  let member : ∀ j, ↥(group (B j)) := fun j => ⟨j, by simp [group]⟩
  let seat := fun j => (rank (B j) (member j)).val
  have small (j) : seat j < i.1 := by
    apply lt_of_lt_of_le (rank (B j) (member j)).isLt
    rw [Fintype.card_coe]
    exact cap _
  have unique (j l) (h : B j = B l) (he : seat j = seat l) : j = l := by
    let u : ↥(group (B l)) := ⟨j, by simp [group, h]⟩
    have transport (k) (hk : B j = k) :
        seat j = (rank k ⟨j, by simp [group, hk]⟩).val := by
      subst k
      rfl
    have hu : seat j = (rank (B l) u).val := transport _ h
    exact congrArg Subtype.val ((rank (B l)).injective (Fin.ext (hu.symm.trans he)) :
      u = member l)
  let row := fun j => (j.val, S (B j), seat j)
  have pos (j) : 0 < proc i j := hw.2.2 _ (List.get_mem _ j)
  have len (j) : proc i j ≤ batchLength (proc i) B (B j) :=
    Finset.le_sup (f := proc i) (by simp)
  have strict (j l) (h : B j < B l) : S (B j) < S (B l) :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right ((pos j).trans_le (len j))) (seq j l h)
  have hn := decoded_middle_list_length_le hx
  have hl : numJobs i ≤ x.length := hn
  have has (j) (hj : j < numJobs i) : Has (List.ofFn row) j :=
    ⟨row ⟨j, hj⟩, List.mem_ofFn.mpr ⟨⟨j, hj⟩, rfl⟩, rfl⟩
  refine ⟨List.ofFn row, ?_, hw.1, hw.2.1, has 0 (hw.1.trans hw.2.1), ?_⟩
  · refine (lengthBound _ x.length ?_).trans (Nat.mul_le_mul_right _ (by simpa using hl))
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    have hs : S (B j) ≤ dueDate i j + i.2.2 :=
      (Nat.le_add_right _ _).trans (due j)
    have hpow : x.length < 2 ^ x.length := Nat.lt_two_pow_self
    exact ⟨Nat.size_le.mpr ((j.isLt.trans_le hl).trans hpow),
      (Nat.size_le_size hs).trans (deadlineBound hx j),
      Nat.size_le.mpr ((((small j).trans hw.2.1).trans_le hl).trans hpow)⟩
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    refine ⟨j.isLt, pos j, small j, has _, ?_⟩
    intro b hb
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hb
    refine ⟨l.isLt, ?_, ?_⟩
    · change S (B j) < S (B l) → S (B j) + proc i j ≤ S (B l)
      intro h
      have hlt : B j < B l := by
        rcases lt_trichotomy (B j) (B l) with h' | h' | h'
        · exact h'
        · exact False.elim (h.ne (congrArg S h'))
        · exact False.elim (h.asymm (strict l j h'))
      exact (Nat.add_le_add_left (len j) _).trans (seq j l hlt)
    · intro h
      change S (B j) = S (B l) at h
      have eq : B j = B l := by
        rcases lt_trichotomy (B j) (B l) with h' | h' | h'
        · exact False.elim ((strict j l h').ne h)
        · exact h'
        · exact False.elim ((strict l j h').ne h.symm)
      refine ⟨?_, fun he => congrArg Fin.val (unique j l eq he)⟩
      have hle := Nat.add_le_add_left (len j) (S (B j))
      rw [eq] at hle
      change S (B j) + proc i j ≤ _
      rw [eq]
      exact hle.trans (due l)

end Helpers

/-- **BOUNDED PARALLEL-BATCHING MAXIMUM LATENESS (`1|p-batch;b<n|L_max`) belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem boundedParallelBatchingMaxLateness_mem_NP :
    boundedParallelBatchingMaxLatenessDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 10 * Polynomial.X + Polynomial.C 13),
    verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [boundedParallelBatchingMaxLatenessDec, verify, hx]
  | some i =>
    simp only [boundedParallelBatchingMaxLatenessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨rs, hl, hv⟩ := complete hx hw hf
      exact ⟨bitEncode rs, by simpa using hl, (verify_iff hx (bitDecode_bitEncode rs)).mpr hv⟩
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at h
      | some rs => exact sound ((verify_iff hx hw).mp h)

end MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingMaxLateness
