/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsackDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to continuous multiple choice knapsack

Use the SAT to VERTEX-COVER reductions and `reduceSS` from `Cslib.Complexity.Karp`.
For each SUBSET-SUM entry `a`, offer `(a + 1, a + 2)` or `(1, 2)`. With `n` blocks and
SUBSET-SUM target `t`, require size at most `t + n` and value at least `t + 2n`.
The difference between value and size is the sum of the fractions, at most `n`.
Thus all fractions must be one and the selected entries must sum to `t` exactly.
An extra zero entry keeps both bounds positive even for an empty input list.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsack

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.Karp

private def block (a : ℕ) : List (ℕ × ℕ) := [(a + 1, a + 2), (1, 2)]

private def instanceOf (as : List ℕ) (t : ℕ) : ContinuousMultipleChoiceKnapsackInstance :=
  (as.map block, t + as.length, t + 2 * as.length)

-- Keep the first option exactly at the positions of the sublist, taking every item in full.
private theorem feasible_of_sublist {l as : List ℕ} (h : l.Sublist as) :
    ContinuousMultipleChoiceKnapsackFeasible (instanceOf as l.sum) := by
  induction h with
  | slnil => exact ⟨[], .nil, [], rfl, by simp, by simp [instanceOf], by simp [instanceOf]⟩
  | cons a _ ih =>
    obtain ⟨us, hu, r, hr, hq, hw, hv⟩ := ih
    refine ⟨(1, 2) :: us, .cons (by simp [block]) hu, 1 :: r, by simp [hr],
      by simpa using hq, ?_, ?_⟩ <;>
      simp only [instanceOf, List.zipWith_cons_cons, List.sum_cons, List.length_cons,
        Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, one_mul] at hw hv ⊢ <;>
      linarith
  | cons_cons a _ ih =>
    obtain ⟨us, hu, r, hr, hq, hw, hv⟩ := ih
    refine ⟨(a + 1, a + 2) :: us, .cons (by simp [block]) hu, 1 :: r, by simp [hr],
      by simpa using hq, ?_, ?_⟩ <;>
      simp only [instanceOf, List.zipWith_cons_cons, List.sum_cons, List.length_cons,
        Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, one_mul] at hw hv ⊢ <;>
      linarith

private def total (f : ℕ × ℕ → ℕ) (r : List ℚ) (us : List (ℕ × ℕ)) : ℚ :=
  (List.zipWith (fun q u => q * (f u : ℚ)) r us).sum

-- The gap can reach the number of blocks only when no item is taken fractionally.
private theorem gap_bound {as : List ℕ} {us : List (ℕ × ℕ)} {r : List ℚ}
    (hu : List.Forall₂ (fun u g => u ∈ g) us (as.map block))
    (hr : r.length = us.length) (hq : ∀ q ∈ r, q ≤ 1) :
    total Prod.snd r us ≤ total Prod.fst r us + as.length ∧
      (total Prod.snd r us = total Prod.fst r us + as.length →
        ∃ l : List ℕ, l.Sublist as ∧ total Prod.fst r us = (l.sum : ℚ) + as.length) := by
  induction as generalizing us r with
  | nil =>
    cases hu
    simp [total]
  | cons a as ih =>
    rw [List.map_cons] at hu
    obtain ⟨u, us, hm, htail, rfl⟩ := List.forall₂_cons_right_iff.mp hu
    cases r with
    | nil => simp at hr
    | cons q r =>
      have hq₁ := hq q (by simp)
      obtain ⟨hb, he⟩ := ih htail (by simpa using hr) (fun p hp => hq p (by simp [hp]))
      simp only [block, List.mem_cons, List.not_mem_nil, or_false] at hm
      have hval : (u.2 : ℚ) = (u.1 : ℚ) + 1 := by
        rcases hm with rfl | rfl <;> norm_cast
      simp only [total, List.zipWith_cons_cons, List.sum_cons, List.length_cons,
        Nat.cast_add, Nat.cast_one, hval, mul_add, mul_one] at hb he ⊢
      refine ⟨by linarith, fun h => ?_⟩
      have hq' : q = 1 := by linarith
      obtain ⟨l, hl, hlw⟩ := he (by linarith)
      rcases hm with rfl | rfl
      · exact ⟨a :: l, hl.cons_cons a, by simp [hq', hlw]; ring⟩
      · exact ⟨l, hl.cons a, by simp [hq', hlw]; ring⟩

private theorem correct (as : List ℕ) (t : ℕ) :
    subsetSumDec (encodeSS as t) = continuousMultipleChoiceKnapsackDec
      (bitEncode (instanceOf (0 :: as) t)) := by
  rw [Bool.eq_iff_iff, subsetSumDec_encodeSS_eq_true]
  simp only [continuousMultipleChoiceKnapsackDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨?_, feasible_of_sublist (hl.cons 0)⟩
    refine ⟨?_, by simp [instanceOf], by simp [instanceOf]⟩
    intro g hg
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
    refine ⟨by simp [block], fun u hu => ?_⟩
    simp only [block, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> simp
  · rintro ⟨_, us, hu, r, hr, hq, hw, hv⟩
    obtain ⟨hb, he⟩ := gap_bound (as := 0 :: as) hu hr (fun q h => (hq q h).2)
    change total Prod.fst r us ≤ ((t + (0 :: as).length : ℕ) : ℚ) at hw
    change ((t + 2 * (0 :: as).length : ℕ) : ℚ) ≤ total Prod.snd r us at hv
    push_cast at hw hv
    obtain ⟨l, hl, hlw⟩ := he (by linarith)
    have ht : l.sum = t := by exact_mod_cast (show (l.sum : ℚ) = t by linarith)
    cases hl with
    | cons _ h => exact ⟨_, h, ht⟩
    | cons_cons _ h => exact ⟨_, h, by simpa using ht⟩

/-! ## Transforming the framed binary input -/

open Cslib.Complexity.PolynomialEncoding (decoded_list_length_le)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst)
open SSVerify (incB incB_encodeNat length_incB)

private theorem polyInc : IsPolyTime (incB true) := by
  let addBit (c a : Bool) := (a && c, [a ^^ c])
  let lastBit (c : Bool) := if c then [true] else []
  have h (c : Bool) : incB c = scan addBit lastBit c := by
    funext x
    induction x generalizing c with
    | nil => rfl
    | cons a x ih => simp only [incB, scan, addBit, List.singleton_append, ih]
  rw [h]
  exact polyScan _ _ _

-- One delimited block, ready to append to the list of blocks.
private def emitBlock (x : Bits) : Bits :=
  delimit (delimit (delimit (incB true x) ++ incB true (incB true x)) ++
    bitEncode ([(1, 2)] : List (ℕ × ℕ)))

private theorem emitBlock_encode (a : ℕ) :
    emitBlock (encodeNat a) = delimit (bitEncode (block a)) := by
  rw [emitBlock, incB_encodeNat, incB_encodeNat]
  rfl

-- The state is (((unprocessed numbers, capacity), value threshold), emitted blocks).
-- Both bounds start at the SUBSET-SUM target; each step adds one to the first and two
-- to the second. Left-associated framing gives each pending bit eight bits of space,
-- so consuming a number pays for both copies of its payload in the emitted block.
private def stateBits (pending b k out : Bits) : Bits :=
  delimit (delimit (delimit pending ++ b) ++ k) ++ out

private def step (s : Bits) : Bits :=
  let pending := firstFrame (firstFrame (firstFrame s))
  if pending.isEmpty then s else
    stateBits (afterFrame pending) (incB true (afterFrame (firstFrame (firstFrame s))))
      (incB true (incB true (afterFrame (firstFrame s))))
      (afterFrame s ++ emitBlock (firstFrame pending))

private theorem polyStep : IsPolyTime step := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hp := (hF.comp hF).comp hF
  have hb := ((hF.comp hF).comp hA).comp polyInc
  have hk := ((hF.comp hA).comp polyInc).comp polyInc
  have he : IsPolyTime emitBlock :=
    (polyPack (polyPack polyInc (polyInc.comp polyInc)) (polyConst _)).comp polyDelimit
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime _⟩
  exact polyIte (hp.comp polyIsEmpty) hid
    (polyPack (polyPack (polyPack (hp.comp hA) hb) hk) (polyAppend hA ((hp.comp hF).comp he)))

-- This bound holds for arbitrary strings, not only states reached on valid instances.
private theorem step_length (s : Bits) : (step s).length ≤ s.length + 60 := by
  unfold step
  dsimp only
  split
  · omega
  · have h₁ := length_frames s
    have h₂ := length_frames (firstFrame s)
    have h₃ := length_frames (firstFrame (firstFrame s))
    have h₄ := length_frames (firstFrame (firstFrame (firstFrame s)))
    have hb := length_incB true (afterFrame (firstFrame (firstFrame s)))
    have hk := length_incB true (afterFrame (firstFrame s))
    have hk' := length_incB true (incB true (afterFrame (firstFrame s)))
    have ha := length_incB true (firstFrame (firstFrame (firstFrame (firstFrame s))))
    have ha' := length_incB true (incB true (firstFrame (firstFrame (firstFrame (firstFrame s)))))
    have hc : (bitEncode ([(1, 2)] : List (ℕ × ℕ))).length = 11 := rfl
    simp only [stateBits, emitBlock, List.length_append, length_delimit, hc]
    omega

private theorem run (as : List ℕ) (b k : ℕ) (out : Bits) (n : ℕ) (hn : as.length ≤ n) :
    step^[n] (stateBits (bitEncode as) (encodeNat b) (encodeNat k) out) =
      stateBits [] (encodeNat (b + as.length)) (encodeNat (k + 2 * as.length))
        (out ++ bitEncode (as.map block)) := by
  induction as generalizing b k out n with
  | nil =>
    have h : step (stateBits [] (encodeNat b) (encodeNat k) out) =
        stateBits [] (encodeNat b) (encodeNat k) out := by simp [step, stateBits]
    simpa [bitEncode_eq_flatMap] using Function.iterate_fixed h n
  | cons a as ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have ha : (delimit (encodeNat a) ++ bitEncode as).isEmpty = false := by
        cases encodeNat a <;> rfl
      have hs : step (stateBits (bitEncode (a :: as)) (encodeNat b) (encodeNat k) out) =
          stateBits (bitEncode as) (encodeNat (b + 1)) (encodeNat (k + 2))
            (out ++ delimit (bitEncode (block a))) := by
        simp only [step, stateBits, firstFrame_delimit, afterFrame_delimit, ha,
          Bool.false_eq_true, ↓reduceIte, bitEncode_cons, BinaryNatEncoding.bitEncode_nat,
          incB_encodeNat, emitBlock_encode]
        rfl
      rw [Function.iterate_succ_apply, hs, ih _ _ _ _ (by simpa using hn)]
      simp only [List.length_cons, List.map_cons, bitEncode_cons, List.append_assoc]
      congr 2 <;> omega

private def start (x : Bits) : Bits :=
  stateBits (delimit (encodeNat 0) ++ afterFrame x) (firstFrame x) (firstFrame x) []

private def finish (s : Bits) : Bits :=
  delimit (afterFrame s) ++ delimit (afterFrame (firstFrame (firstFrame s))) ++
    afterFrame (firstFrame s)

private def transform : Bits → Bits :=
  finish ∘ ((fun s => step^[(bitEncode s).length + 1] s) ∘ start)

private theorem polyStart : IsPolyTime start :=
  polyPack (polyPack (polyPack (polyAppend (polyConst _) polyAfterFrame) polyFirstFrame)
    polyFirstFrame) (polyConst [])

private theorem polyFinish : IsPolyTime finish :=
  polyAppend (polyPack polyAfterFrame
    (((polyFirstFrame.comp polyFirstFrame).comp polyAfterFrame).comp polyDelimit))
    (polyFirstFrame.comp polyAfterFrame)

private theorem polyTransform : IsPolyTime transform := by
  refine (polyStart.comp (polyStep.iterate 180 ?_)).comp polyFinish
  intro s
  rw [length_bitEncode_bits, length_bitEncode_bits, ← show 3 * 60 = 180 by decide, ← Nat.mul_add]
  exact Nat.mul_le_mul_left 3 (step_length s)

private theorem transform_encode (as : List ℕ) (t : ℕ) :
    transform (encodeSS as t) = bitEncode (instanceOf (0 :: as) t) := by
  have hs : start (encodeSS as t) = stateBits (bitEncode (0 :: as)) (encodeNat t)
      (encodeNat t) [] := by
    simp only [start, encodeSS, firstFrame_delimit, afterFrame_delimit, List.flatMap_cons,
      bitEncode_eq_flatMap, BinaryNatEncoding.bitEncode_nat]
  have hn : (0 :: as).length ≤ (bitEncode (start (encodeSS as t))).length + 1 := by
    rw [hs, length_bitEncode_bits]
    have := decoded_list_length_le (bitDecode_bitEncode (0 :: as))
    simp only [stateBits, List.length_append, length_delimit]
    omega
  simp only [transform, Function.comp_apply]
  rw [hs] at hn ⊢
  rw [run _ _ _ _ _ hn]
  simp only [finish, stateBits, firstFrame_delimit, afterFrame_delimit, List.nil_append,
    List.append_assoc]
  rfl

/-- **SAT reduces to CONTINUOUS MULTIPLE CHOICE KNAPSACK.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [MP11]; Ibaraki (1980). -/
public theorem satDec_polyManyOneRed_continuousMultipleChoiceKnapsack :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec continuousMultipleChoiceKnapsackDec := by
  refine satDec_polyManyOneRed_cliqueDec.trans (cliqueDec_polyManyOneRed_indSetDec.trans
    (indSetDec_polyManyOneRed_vertexCoverDec.trans ?_))
  refine ⟨transform ∘ reduceSS, isPolyTime_reduceSS.comp polyTransform, fun x => ?_⟩
  rw [vertexCoverDec_eq_subsetSumDec_reduceSS, Function.comp_apply]
  -- `reduceSS` maps a failed parse or a wrong number of pair bits to `encodeSS [] 1`.
  suffices ∀ as t, subsetSumDec (encodeSS as t) =
      continuousMultipleChoiceKnapsackDec (transform (encodeSS as t)) by
    unfold reduceSS
    split
    · split
      · apply this
      · exact this [] 1
    · exact this [] 1
  intro as t
  rw [transform_encode, correct]

end MetaMathlibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsack
