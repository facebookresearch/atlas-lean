/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorSchedulingTwoProcessorsDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MultiprocessorScheduling
import CSLibExt.Computability.Complexity.CookLevin.InitFamily
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MULTIPROCESSOR SCHEDULING with two processors is NP-hard

This module proves `satDec_polyManyOneRed_multiprocessorSchedulingTwoProcessors`: SAT has a
polynomial-time many-one reduction to MULTIPROCESSOR SCHEDULING with `m = 2` processors
(`P2||C_max`).

The reduction is derived here. For the underlying NP-hardness result: M. R. Garey and
D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*,
W. H. Freeman (1979), problem [SS8] and Section 3.2.1 (not read; unverified); J. K. Lenstra,
A. H. G. Rinnooy Kan, and P. Brucker, Annals of Discrete Mathematics 1 (1977), 343-362,
doi:10.1016/S0167-5060(08)70743-X, Theorem 3(a) (not read; unverified); R. M. Karp, in
*Complexity of Computer Computations*, Plenum Press (1972), 85-103,
doi:10.1007/978-1-4684-2001-2_9 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingTwoProcessors

open BitstringEncoding ComplexityTheory Partition
open MultiprocessorScheduling (MultiprocessorSchedulingInstance)
open MetaMathlibExt.Complexity.NPComplete.BinPacking (BinPackingFeasible)
open Computability (encodeNat decodeNat)

/-! ### The scheduling instance -/

-- The reduction starts from a SUBSET SUM instance `xs` with target `b` and `xs.sum = 2 * b`,
-- and a scale `N > xs.length`. Each item `x` becomes a task of length `N * x + 1`, there are
-- `2` processors, and the deadline is `D = N * (b + 1) - 1 = N * b + N - 1`.
private def lens (N : ℕ) (xs : List ℕ) : List ℕ := xs.map fun x => N * x + 1

private def inst (N b : ℕ) (xs : List ℕ) : MultiprocessorSchedulingInstance :=
  (lens N xs, 2, N * (b + 1) - 1)

private theorem sum_lens (N : ℕ) (xs : List ℕ) : (lens N xs).sum = N * xs.sum + xs.length := by
  induction xs with
  | nil => simp [lens]
  | cons x xs ih =>
    simp only [lens, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih]
    ring

section Correctness

variable {N b : ℕ} {xs : List ℕ}

-- `N * x + t ≤ N * (b + 1) - 1` forces `x ≤ b`.
private theorem le_of_scaled (hN : 0 < N) {x t : ℕ} (h : N * x + t ≤ N * (b + 1) - 1) :
    x ≤ b := by
  by_contra hx
  have := Nat.mul_le_mul_left N (show b + 1 ≤ x by omega)
  have := Nat.mul_pos hN (show 0 < b + 1 by omega)
  omega

private theorem wellFormed_inst (h2 : 2 ≤ N) : WellFormed (inst N b xs) := by
  have hD : 0 < N * (b + 1) - 1 := by
    have := Nat.mul_le_mul h2 (show 1 ≤ b + 1 by omega)
    omega
  refine ⟨⟨?_, by simp [inst], hD⟩, rfl⟩
  intro l hl
  simp only [inst, lens, List.mem_map] at hl
  obtain ⟨x, -, rfl⟩ := hl
  omega

-- A balanced split gives two bins: the chosen items, of total length `N * b + |T|`, and the
-- others, of total length `N * b + (n - |T|)`, both at most `D` since `n < N`.
private theorem binPacking_of_sublist (hN : xs.length < N) {T : List ℕ} (hT : T.Sublist xs)
    (hsum : xs.sum = 2 * b) (hTb : T.sum = b) :
    BinPackingFeasible (lens N xs, N * (b + 1) - 1, 2) := by
  obtain ⟨R, hR⟩ := hT.exists_perm_append
  have hlen : T.length + R.length = xs.length := by
    rw [hR.length_eq, List.length_append]
  have hRs : R.sum = b := by
    have := hR.sum_eq
    rw [List.sum_append] at this
    omega
  have hDe : N * (b + 1) = N * b + N := by ring
  refine ⟨[lens N T, lens N R], rfl, ?_, ?_⟩
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, lens, ← List.map_append]
    exact (hR.map _).symm
  · intro bin hbin
    change bin.sum ≤ N * (b + 1) - 1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbin
    rcases hbin with rfl | rfl
    · rw [sum_lens, hTb]
      omega
    · rw [sum_lens, hRs]
      omega

-- Conversely, from two bins of capacity `D`: every entry of a bin is some `N * x + 1`, so the
-- bins are the images of two lists `T₁`, `T₂` that together are a permutation of the items.
-- The bins give `N * s₁ + |T₁| ≤ D` and `N * s₂ + |T₂| ≤ D` for their totals `s₁`, `s₂`, so
-- `s₁ ≤ b` and `s₂ ≤ b`, and `s₁ + s₂ = 2 * b` gives `s₁ = b`.
private theorem sublist_of_binPacking (h2 : 2 ≤ N) (hsum : xs.sum = 2 * b)
    (hf : BinPackingFeasible (lens N xs, N * (b + 1) - 1, 2)) :
    ∃ T : List ℕ, T.Sublist xs ∧ T.sum = b := by
  obtain ⟨bins, hlen, hperm, hcap⟩ := hf
  obtain ⟨B₁, B₂, rfl⟩ := List.length_eq_two.mp hlen
  have hN : 0 < N := by omega
  let g : ℕ → ℕ := fun y => (y - 1) / N
  have hgf (x : ℕ) : g (N * x + 1) = x := by
    simp only [g, Nat.add_sub_cancel]
    exact Nat.mul_div_cancel_left x hN
  have hperm' : (B₁ ++ B₂).Perm (lens N xs) := by simpa using hperm
  have hback (B : List ℕ) (hB : ∀ y ∈ B, y ∈ lens N xs) : lens N (B.map g) = B := by
    simp only [lens, List.map_map]
    conv_rhs => rw [← List.map_id B]
    refine List.map_congr_left fun y hy => ?_
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp (hB y hy)
    simp [hgf]
  have h₁ : lens N (B₁.map g) = B₁ :=
    hback B₁ fun y hy => hperm'.subset (List.mem_append_left _ hy)
  have h₂ : lens N (B₂.map g) = B₂ :=
    hback B₂ fun y hy => hperm'.subset (List.mem_append_right _ hy)
  have hxs : ((B₁ ++ B₂).map g).Perm xs := by
    have := hperm'.map g
    simpa [lens, List.map_map, Function.comp_def, hgf] using this
  have hs₁ := hcap B₁ (by simp)
  have hs₂ := hcap B₂ (by simp)
  rw [← h₁, sum_lens] at hs₁
  rw [← h₂, sum_lens] at hs₂
  have hle₁ := le_of_scaled hN hs₁
  have hle₂ := le_of_scaled hN hs₂
  rw [List.map_append] at hxs
  have htot := hxs.sum_eq
  rw [List.sum_append] at htot
  obtain ⟨T, hTp, hTs⟩ :=
    ((List.sublist_append_left (B₁.map g) (B₂.map g)).subperm.trans hxs.subperm)
  exact ⟨T, hTs, by rw [hTp.sum_eq]; omega⟩

private theorem inst_iff (h2 : 2 ≤ N) (hN : xs.length < N) (hsum : xs.sum = 2 * b) :
    (WellFormed (inst N b xs) ∧ MultiprocessorSchedulingTwoProcessorsFeasible (inst N b xs)) ↔
      ∃ T : List ℕ, T.Sublist xs ∧ T.sum = b := by
  rw [and_iff_right (wellFormed_inst h2), MultiprocessorSchedulingTwoProcessorsFeasible, inst,
    MultiprocessorScheduling.feasible_iff_binPackingFeasible _ _ (by norm_num)]
  exact ⟨sublist_of_binPacking h2 hsum, fun ⟨T, hT, hTb⟩ => binPacking_of_sublist hN hT hsum hTb⟩

end Correctness

/-! ### Writing the instance -/

section Writing

open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)
open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.Karp.Emit3 (encodeNat_bit0 encodeNat_bit1)

-- Binary forms, least significant bit first, of the numbers of the instance with
-- `N = 2 ^ (k + 1)`.
private theorem encodeNat_shift (k x : ℕ) (hx : 0 < x) :
    encodeNat (2 ^ k * x) = List.replicate k false ++ encodeNat x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, show 2 ^ k * 2 * x = 2 * (2 ^ k * x) by ring,
      encodeNat_bit0 _ (by positivity), ih, List.replicate_succ, List.cons_append]

private theorem encodeNat_item (k x : ℕ) :
    encodeNat (2 ^ (k + 1) * x + 1) =
      if (encodeNat x).isEmpty then [true]
      else true :: (List.replicate k false ++ encodeNat x) := by
  rw [pow_succ, show 2 ^ k * 2 * x + 1 = 2 * (2 ^ k * x) + 1 by ring, encodeNat_bit1]
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rfl
  · have : (encodeNat x).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]
      intro h
      have := Cslib.Complexity.Karp.Emit3.encodeNat_eq_nil.mp h
      omega
    rw [this, encodeNat_shift k x hx]
    rfl

private theorem encodeNat_deadline (k b : ℕ) :
    encodeNat (2 ^ k * (b + 1) - 1) = List.replicate k true ++ encodeNat b := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k * (b + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h2k : 2 ^ (k + 1) * (b + 1) = 2 * (2 ^ k * (b + 1)) := by ring
    rw [show 2 ^ (k + 1) * (b + 1) - 1 = 2 * (2 ^ k * (b + 1) - 1) + 1 by omega, encodeNat_bit1,
      ih, List.replicate_succ, List.cons_append]

-- The input `z` is the SUBSET SUM encoding: a frame holding `b`, then one frame per item.
-- `itemBits z p` writes `2 ^ (|z| + 1) * x + 1` from the bits `p` of `x`, and `deadlineBits z`
-- writes `2 ^ (|z| + 1) * (b + 1) - 1`.
private def itemBits (z p : List Bool) : List Bool :=
  if p.isEmpty then [true] else true :: (List.replicate z.length false ++ p)

private def deadlineBits (z : List Bool) : List Bool :=
  List.replicate (z.length + 1) true ++ firstFrame z

-- One frame `itemBits z p` per item frame `p` of `z`, by index.
private def perItem (z : List Bool) : List Bool :=
  (List.range (afterFrame z).length).flatMap fun i =>
    if frameLt (encodeNat i) (afterFrame z) then
      delimit (itemBits z (frameAt (encodeNat i) (afterFrame z))) else []

private def writer (z : List Bool) : List Bool :=
  delimit (perItem z) ++ (delimit (bitEncode (2 : ℕ)) ++ deadlineBits z)

private theorem perItem_spec (xs : List ℕ) (b : ℕ) :
    perItem (encodeSS xs b) =
      xs.flatMap fun x => delimit (itemBits (encodeSS xs b) (encodeNat x)) := by
  have hitems : afterFrame (encodeSS xs b) = ((xs.map encodeNat).map delimit).flatten := by
    simp [encodeSS, List.flatMap, Function.comp_def]
  have hblocks : undelimitBlocks (afterFrame (encodeSS xs b)) = some (xs.map encodeNat) := by
    rw [hitems, undelimitBlocks_flatten_delimit]
  have hn : xs.length ≤ (afterFrame (encodeSS xs b)).length := by
    rw [show afterFrame (encodeSS xs b) = xs.flatMap (fun a => delimit (encodeNat a)) by
      simp [encodeSS]]
    exact Cslib.Complexity.Karp.SSVerify.length_le_flatMap xs
  unfold perItem
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hn
  rw [hr, List.range_add, List.flatMap_append]
  have htail : ((List.range r).map (xs.length + ·)).flatMap (fun i =>
      if frameLt (encodeNat i) (afterFrame (encodeSS xs b)) then
        delimit (itemBits (encodeSS xs b) (frameAt (encodeNat i) (afterFrame (encodeSS xs b))))
      else []) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro i hi
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hi
    simp [frameLt, hblocks, Computability.decode_encodeNat]
  rw [htail, List.append_nil]
  have hhead := Cslib.Complexity.CookLevin.InitFamily.map_range_getD xs
    (fun x => delimit (itemBits (encodeSS xs b) (encodeNat x)))
  rw [show xs.flatMap (fun x => delimit (itemBits (encodeSS xs b) (encodeNat x))) =
    (xs.map fun x => delimit (itemBits (encodeSS xs b) (encodeNat x))).flatten from rfl, ← hhead]
  refine congrArg List.flatten (List.map_congr_left ?_)
  intro i hi
  have hi' : i < xs.length := List.mem_range.mp hi
  simp [frameLt, frameAt, hblocks, Computability.decode_encodeNat, hi']

private theorem writer_spec (xs : List ℕ) (b : ℕ) :
    writer (encodeSS xs b) = bitEncode (inst (2 ^ ((encodeSS xs b).length + 1)) b xs) := by
  set k := (encodeSS xs b).length
  have hdue : deadlineBits (encodeSS xs b) = encodeNat (2 ^ (k + 1) * (b + 1) - 1) := by
    rw [encodeNat_deadline]
    change List.replicate (k + 1) true ++ firstFrame (encodeSS xs b) = _
    rw [show firstFrame (encodeSS xs b) = encodeNat b by simp [encodeSS]]
  have hitem (x : ℕ) :
      itemBits (encodeSS xs b) (encodeNat x) = encodeNat (2 ^ (k + 1) * x + 1) := by
    rw [encodeNat_item]
    rfl
  have hjobs : perItem (encodeSS xs b) = bitEncode (lens (2 ^ (k + 1)) xs) := by
    rw [perItem_spec, bitEncode_eq_flatMap, lens, List.flatMap_map]
    simp only [hitem]
    rfl
  unfold writer
  rw [hjobs, hdue]
  rfl

private theorem polyPerItem : IsPolyTime perItem := by
  have hidx : IsPolyTime fun s : List Bool => encodeNat (firstFrame s).length := by
    simpa using (PolyCount.length polyFirstFrame).binary
  have hitems := polyAfterFrame.comp polyAfterFrame
  have hat := polyFrameAt hidx hitems
  have hlt := polyFrameLt hidx hitems
  have hz := polyAfterFrame.comp (polySize Polynomial.X)
  have hitem : IsPolyTime fun s => itemBits (afterFrame s) (frameAt
      (encodeNat (firstFrame s).length) (afterFrame (afterFrame s))) := by
    have hrest := polyAppend (polyConst [true]) (polyAppend (by simpa using hz) hat)
    exact polyIte (hat.comp polyIsEmpty) (polyConst [true]) (by simpa using hrest)
  have hbody := polyIte hlt (hitem.comp polyDelimit) (polyConst [])
  exact polyFlatMapRange (n := fun z => (afterFrame z).length)
    (PolyCount.length polyAfterFrame) (by simpa [Function.comp_def] using hbody)

private theorem polyOnes : IsPolyTime fun z : List Bool => List.replicate (z.length + 1) true := by
  convert polyScan (fun (_ : Unit) _ => ((), [true])) (fun _ => [true]) () using 1
  funext z
  induction z with
  | nil => rfl
  | cons b z ih => simp only [scan, List.length_cons, List.replicate_succ, ← ih]; rfl

private theorem polyWriter : IsPolyTime writer := by
  have hd : IsPolyTime deadlineBits := polyAppend polyOnes polyFirstFrame
  exact polyAppend (polyPerItem.comp polyDelimit) (polyAppend (polyConst _) hd)

end Writing

-- PARTITION reduces to MULTIPROCESSOR SCHEDULING with two processors: after the map to
-- SUBSET SUM with doubled items, `writer` writes the instance with `N = 2 ^ (|z| + 1)`, and
-- undecodable inputs go to the empty bit string, which decodes to no instance.
private theorem partitionDec_polyManyOneRed :
    Cslib.Complexity.PolyManyOneRed partitionDec multiprocessorSchedulingTwoProcessorsDec := by
  classical
  have valid := Cslib.Complexity.PolynomialEncoding.FrameLoop.polyDecodable_list
    Cslib.Complexity.PolynomialEncoding.FrameLoop.polyDecodable_nat (fun x => x)
    ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, Cslib.Complexity.PolynomialEncoding.FrameLoop.polyIte valid
    (MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyWriter)
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []), fun x => ?_⟩
  cases h : bitDecode (α := List ℕ) x with
  | none =>
    simp only [partitionDec, h, Option.isSome_none, Bool.false_eq_true, ite_false]
    rfl
  | some as =>
    have total : (as.map (· * 2)).sum = 2 * as.sum := by
      simpa [Nat.mul_comm] using List.sum_map_mul_right as id 2
    have hlen : (as.map (· * 2)).length ≤ (Cslib.Complexity.Karp.encodeSS (as.map (· * 2))
        as.sum).length := by
      have := Cslib.Complexity.Karp.SSVerify.length_le_flatMap (as.map (· * 2))
      simp only [Cslib.Complexity.Karp.encodeSS, List.length_append]
      omega
    set k := (Cslib.Complexity.Karp.encodeSS (as.map (· * 2)) as.sum).length
    have h2 : 2 ≤ 2 ^ (k + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := k); omega
    have hN : (as.map (· * 2)).length < 2 ^ (k + 1) :=
      lt_of_le_of_lt hlen (lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right
        (by norm_num) (Nat.le_succ k)))
    simp only [partitionDec, h, Option.isSome_some, ite_true, Function.comp_apply,
      reduceToSubsetSum, writer_spec, multiprocessorSchedulingTwoProcessorsDec, bitDecode_bitEncode]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, inst_iff h2 hN total,
      feasible_iff_doubled_sublist]

/-- **SAT reduces to MULTIPROCESSOR SCHEDULING with two processors.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS8] and Section 3.2.1; Lenstra,
Rinnooy Kan, and Brucker (1977), Theorem 3(a); Karp (1972). -/
public theorem satDec_polyManyOneRed_multiprocessorSchedulingTwoProcessors :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiprocessorSchedulingTwoProcessorsDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    partitionDec_polyManyOneRed

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingTwoProcessors
