/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnboundedKnapsackDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.SubsetSum
import CSLibExt.Computability.Complexity.Karp.CliqueEmit
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import MathlibExt.Data.List.SublistSum

/-!
# SUBSET SUM reduces to UNBOUNDED KNAPSACK

For a list of length `n` and target `t`, offer two items at each position `i < n`.
Skipping the entry costs `2^i + (t + 1) * 2^n`; taking it adds the entry times `2^n`.
Set each value equal to its weight, and both bounds to `(n + 1) * (t + 1) * 2^n - 1`.
This exact total ends in `n` ones and allows at most `n` items. Thus there can be no
carries in those bits: each position is used exactly once, leaving the subset sum in
the high part after subtracting the fixed charge for `n` items.

The bit-string construction uses the range and frame combinators. As in
`CSLibExt.Computability.Complexity.Karp.WeightedTardyJobs`, the reduction out of PARTITION
supplies canonical SUBSET SUM inputs; here we first reduce SUBSET SUM to PARTITION to
handle arbitrary, including malformed, inputs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnboundedKnapsack

open BitstringEncoding Computability Cslib.Complexity Cslib.Complexity.Karp Finset

private def weight (n t i a : ℕ) : ℕ := 2 ^ i + (t + 1 + a) * 2 ^ n

private def target (n t : ℕ) : ℕ := (n + 1) * (t + 1) * 2 ^ n - 1

-- `r` is a pending carry, counted as `r` additional copies of the units bit.
-- To make the low bit one we must spend 2q + 1 copies, retaining only q in the
-- next column. Induction shows there is no room to lose the extra q copies.
private theorem no_carries (n r : ℕ) (c : ℕ → ℕ) (y z : ℕ)
    (hcount : r + ∑ i ∈ range n, c i ≤ n)
    (hsum : r + (∑ i ∈ range n, c i * 2 ^ i) + y * 2 ^ n + 1 = z * 2 ^ n) :
    r + ∑ i ∈ range n, c i = n ∧ (r = 0 → ∀ i < n, c i = 1) := by
  induction n generalizing r c with
  | zero => exact ⟨Nat.eq_zero_of_le_zero hcount, by simp⟩
  | succ n ih =>
    rw [sum_range_succ'] at hcount
    simp only [sum_range_succ', pow_succ, pow_zero, mul_one, ← mul_assoc, ← sum_mul] at hsum
    let q := (r + c 0) / 2
    have hodd : r + c 0 = 2 * q + 1 := by unfold q; omega
    obtain ⟨he, hu⟩ := ih q (fun i => c (i + 1)) (by omega) (by omega)
    rw [sum_range_succ']
    refine ⟨by omega, fun hr i hi => ?_⟩
    cases i with
    | zero => omega
    | succ i => exact hu (by omega) i (by omega)

-- Separate the multiplicities of positions (`c`) from the sum of the taken entries (`v`).
private theorem exact_total (n t v : ℕ) (c : ℕ → ℕ) :
    (∑ i ∈ range n, c i * 2 ^ i) + ((∑ i ∈ range n, c i) * (t + 1) + v) * 2 ^ n =
        target n t ↔ (∀ i < n, c i = 1) ∧ v = t := by
  have hp := Nat.two_pow_pos n
  have hpos : 1 ≤ (n + 1) * (t + 1) * 2 ^ n :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hp
  rw [target, eq_comm, Nat.sub_eq_iff_eq_add hpos, eq_comm]
  have finish (hc : ∀ i < n, c i = 1) :
      (∑ i ∈ range n, c i * 2 ^ i) + ((∑ i ∈ range n, c i) * (t + 1) + v) * 2 ^ n + 1 =
        (n + 1) * (t + 1) * 2 ^ n ↔ v = t := by
    have h₁ : ∑ i ∈ range n, c i = n := by
      simpa using sum_congr (s₁ := range n) (f := c) (g := fun _ => (1 : ℕ)) rfl
        (fun i hi => hc i (mem_range.mp hi))
    have h₂ : (∑ i ∈ range n, c i * 2 ^ i) + 1 = 2 ^ n := by
      have h := sum_congr (s₁ := range n) (f := fun i => c i * 2 ^ i)
        (g := fun i => 2 ^ i) rfl (fun i hi => by rw [hc i (mem_range.mp hi), one_mul])
      rw [h]
      simpa using geom_sum_mul_add (1 : ℕ) n
    rw [h₁, add_right_comm _ _ 1, h₂, add_comm, ← Nat.succ_mul, Nat.mul_left_inj hp.ne',
      Nat.succ_mul n]
    omega
  constructor
  · intro h
    have hcount : (∑ i ∈ range n, c i) ≤ n := by
      by_contra! hlt
      have : (n + 1) * (t + 1) * 2 ^ n ≤ ((∑ i ∈ range n, c i) * (t + 1) + v) * 2 ^ n :=
        Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hlt).trans (Nat.le_add_right _ _))
      omega
    have hc := (no_carries n 0 c ((∑ i ∈ range n, c i) * (t + 1) + v)
      ((n + 1) * (t + 1)) (by simpa) (by simpa using h)).2 rfl
    exact ⟨hc, (finish hc).mp h⟩
  · rintro ⟨hc, hv⟩
    exact (finish hc).mpr hv

private def items (n : ℕ) (f : ℕ → ℕ) := (List.range n).map fun i => (f i, f i)

-- Split the multiplicity list at the boundary between the take and skip items.
private theorem two_blocks (n b : ℕ) (f g : ℕ → ℕ) :
    UnboundedKnapsackFeasible (items n f ++ items n g, b, b) ↔
      ∃ u w : ℕ → ℕ, (∑ i ∈ range n, (u i * f i + w i * g i)) = b := by
  let xs := items n f ++ items n g
  have hlen : xs.length = n + n := by simp [xs, items]
  have score (m : List ℕ) (p : ℕ × ℕ → ℕ) (hp : ∀ a, p (a, a) = a) :
      (∑ i ∈ range xs.length, m.getD i 0 * p (xs.getD i (0, 0))) =
        ∑ i ∈ range n, (m.getD i 0 * f i + m.getD (n + i) 0 * g i) := by
    rw [hlen, sum_range_add, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hl : xs.getD i (0, 0) = (f i, f i) := by
      unfold xs
      rw [List.getD_append _ _ _ _ (by simpa [items] using mem_range.mp hi)]
      simp [items, mem_range.mp hi]
    have hr : xs.getD (n + i) (0, 0) = (g i, g i) := by
      unfold xs
      rw [List.getD_append_right _ _ _ _ (by simp [items])]
      simp [items, mem_range.mp hi]
    rw [hl, hr, hp, hp]
  change UnboundedKnapsackFeasible (xs, b, b) ↔ _
  simp only [UnboundedKnapsackFeasible, score _ Prod.fst (fun _ => rfl),
    score _ Prod.snd (fun _ => rfl), ← le_antisymm_iff]
  constructor
  · rintro ⟨m, _, hm⟩
    exact ⟨fun i => m.getD i 0, fun i => m.getD (n + i) 0, hm⟩
  · rintro ⟨u, w, hw⟩
    refine ⟨(List.range n).map u ++ (List.range n).map w, by simp [hlen], ?_⟩
    refine Eq.trans (sum_congr rfl ?_) hw
    intro i hi
    rw [List.getD_append _ _ _ _ (by simpa using mem_range.mp hi),
      List.getD_append_right _ _ _ _ (by simp)]
    simp [mem_range.mp hi]

private def instanceOf (n t : ℕ) (a : ℕ → ℕ) : UnboundedKnapsackInstance :=
  (items n (fun i => weight n t i (a i)) ++ items n (fun i => weight n t i 0),
    target n t, target n t)

private theorem cost (n t : ℕ) (a u w : ℕ → ℕ) :
    (∑ i ∈ range n, (u i * weight n t i (a i) + w i * weight n t i 0)) = target n t ↔
      (∀ i < n, u i + w i = 1) ∧ (∑ i ∈ range n, u i * a i) = t := by
  rw [← exact_total n t (∑ i ∈ range n, u i * a i) (fun i => u i + w i)]
  refine iff_of_eq (congrArg (· = target n t) ?_)
  simp only [sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold weight
  ring

private theorem feasible_iff (as : List ℕ) (t : ℕ) :
    UnboundedKnapsackFeasible (instanceOf as.length t (fun i => as.getD i 0)) ↔
      ∃ l : List ℕ, l.Sublist as ∧ l.sum = t := by
  have hsub := List.exists_sublist_map_sum_eq_iff (List.range as.length) List.nodup_range
    (fun i => as.getD i 0) t
  rw [EmitClique.map_getD_range] at hsub
  rw [instanceOf, two_blocks, hsub]
  simp only [cost, List.mem_range]
  constructor
  · rintro ⟨u, w, hcount, hsum⟩
    refine ⟨(range as.length).filter (fun i => u i = 1),
      fun i hi => mem_range.mp (mem_filter.mp hi).1, ?_⟩
    rw [sum_filter]
    refine Eq.trans (sum_congr rfl ?_) hsum
    intro i hi
    have := hcount i (mem_range.mp hi)
    rcases show u i = 0 ∨ u i = 1 by omega with h | h <;> simp [h]
  · rintro ⟨s, hs, hsum⟩
    refine ⟨fun i => if i ∈ s then 1 else 0, fun i => if i ∈ s then 0 else 1,
      fun i _ => by by_cases hi : i ∈ s <;> simp [hi], ?_⟩
    have hsub' : s ⊆ range as.length := fun i hi => mem_range.mpr (hs i hi)
    simp only [ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr hsub', hsum]

/-! ### The encoded reduction -/

open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan BinaryNatArith
open ComplexityTheory.PolyTime (comp2 natBits bitsNat shiftUnary)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private abbrev Bits := List Bool

private def marks (x : Bits) := frameMarks (afterFrame x)

private def entry (x : Bits) (i : ℕ) := decodeNat (frameAt (encodeNat i) (afterFrame x))

private def transform (x : Bits) : Bits :=
  bitEncode (instanceOf (marks x).length (decodeNat (firstFrame x)) (entry x))

private theorem polyMarks : IsPolyTime marks :=
  polyAfterFrame.comp (show IsPolyTime frameMarks from polyScan _ _ _)

-- The range combinator supplies a unary index. Two shifts, by this index and by
-- the number of frames, suffice; we never iterate up to a binary input value.
private theorem polyItems {a : Bits → ℕ → ℕ}
    (ha : IsPolyTime fun s => a (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun x => bitEncode (items (marks x).length
      (fun i => weight (marks x).length (decodeNat (firstFrame x)) i (a x i))) := by
  have h₁ : IsPolyTime (fun _ : Bits => (1 : ℕ)) := ComplexityTheory.PolyTime.const 1
  have hi : IsPolyTime (fun s => 2 ^ (firstFrame s).length : Bits → ℕ) := by
    simpa using comp2 h₁ polyFirstFrame shiftUnary
  have ht := (polyAfterFrame.comp polyFirstFrame).comp bitsNat
  have hhigh := comp2 (comp2 (comp2 ht h₁ isPolyTime_natAdd) ha isPolyTime_natAdd)
    (polyAfterFrame.comp polyMarks) shiftUnary
  have hw := (comp2 hi hhigh isPolyTime_natAdd).comp natBits
  simp only [items, bitEncode_eq_flatMap, List.flatMap_map]
  apply polyFlatMapRange (PolyCount.length polyMarks)
  exact (polyPack hw hw).comp polyDelimit

private theorem polyTransform : IsPolyTime transform := by
  have h₁ : IsPolyTime (fun _ : Bits => (1 : ℕ)) := ComplexityTheory.PolyTime.const 1
  have hn := polyMarks.comp ComplexityTheory.PolyTime.length
  have ht := polyFirstFrame.comp bitsNat
  have hprod := comp2 (comp2 hn h₁ isPolyTime_natAdd) (comp2 ht h₁ isPolyTime_natAdd)
    isPolyTime_natMul
  have hb := (comp2 (comp2 hprod polyMarks shiftUnary) h₁ isPolyTime_natSub).comp natBits
  have hu := polyItems (a := entry) ((polyFrameAt (PolyCount.length polyFirstFrame).binary
    (polyAfterFrame.comp polyAfterFrame)).comp bitsNat)
  have hw := polyItems (a := fun _ _ => 0) (ComplexityTheory.PolyTime.const 0)
  unfold transform instanceOf
  simp only [PolyRaw.encode_pair, PolyRaw.encode_append]
  exact polyPack (polyAppend hu hw) (polyPack hb hb)

private theorem transform_encode (as : List ℕ) (t : ℕ) :
    transform (encodeSS as t) = bitEncode (instanceOf as.length t (fun i => as.getD i 0)) := by
  have he : encodeSS as t = delimit (encodeNat t) ++ bitEncode as :=
    (SSVerify.bitEncode_cons_eq_encodeSS as t).symm
  have hm : marks (encodeSS as t) = List.replicate as.length true := by
    rw [marks, he, afterFrame_delimit, PolyRaw.encode_list, frameMarks_frames, List.length_map]
  have ha : entry (encodeSS as t) = fun i => as.getD i 0 := by
    funext i
    rw [entry, he, afterFrame_delimit, frameAt, PolyRaw.encode_list,
      undelimitBlocks_flatten_delimit, decode_encodeNat]
    change decodeNat ((as.map encodeNat).getD i (encodeNat 0)) = _
    rw [List.getD_map, decode_encodeNat]
  rw [transform, hm, List.length_replicate, ha, he, firstFrame_delimit, decode_encodeNat]

private theorem transform_correct (as : List ℕ) (t : ℕ) :
    subsetSumDec (encodeSS as t) = unboundedKnapsackDec (transform (encodeSS as t)) := by
  rw [Bool.eq_iff_iff, subsetSumDec_encodeSS_eq_true, transform_encode]
  simp only [unboundedKnapsackDec, bitDecode_bitEncode, decide_eq_true_eq, feasible_iff]

/-- **SUBSET SUM reduces to UNBOUNDED KNAPSACK.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), UNBOUNDED KNAPSACK. -/
public theorem subsetSumDec_polyManyOneRed_unboundedKnapsack :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.subsetSumDec unboundedKnapsackDec := by
  apply Partition.subsetSum_polyManyOneRed_partition.trans
  refine ⟨transform ∘ Partition.reduceToSubsetSum,
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyTransform, fun x => ?_⟩
  rw [Partition.reduceToSubsetSum_correct, Function.comp_apply]
  unfold Partition.reduceToSubsetSum
  split
  · exact transform_correct _ _
  · exact transform_correct [] 1

end MetaMathlibExt.Complexity.NPComplete.UnboundedKnapsack
