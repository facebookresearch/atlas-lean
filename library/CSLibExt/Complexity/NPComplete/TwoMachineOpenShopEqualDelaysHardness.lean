/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineOpenShopEqualDelaysDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Partition
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.CookLevin.InitFamily
import CSLibExt.Computability.Complexity.Karp.FlowShop.Hardness
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# PARTITION reduces to two-machine open shop with equal delays

For weights of total `b`, the reduction gives each job twice its weight on machine one,
zero time on machine two and delay `b`. The makespan bound is `2 * b`.

This construction is derived here. The bit map starts with the PARTITION-to-SUBSET-SUM
machine, then writes one job per doubled weight, copying the sum into every job.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopEqualDelays

open BitstringEncoding ComplexityTheory Computability Partition
open TwoMachineFlowShopTwoDelayValues (TwoMachineFlowShopTwoDelayValuesInstance)
open TwoMachineOpenShopTwoDelayValues (TwoMachineOpenShopTwoDelayValuesFeasible)

private def shopOfLengths (xs : List ℕ) (b : ℕ) : TwoMachineFlowShopTwoDelayValuesInstance :=
  (b, b, xs.map (fun a => (a, 0, b)), 2 * b)

-- Pick the indices starting before the midpoint. Both windows are full, even when
-- some of the jobs have duration zero.
private theorem splitAtMidpoint {xs : List ℕ} {b : ℕ} (total : xs.sum = 2 * b)
    (t : ℕ → ℕ) (ends : ∀ j < xs.length, t j + xs.getD j 0 ≤ 2 * b)
    (early : ∀ j < xs.length, t j < b → t j + xs.getD j 0 ≤ b)
    (sep : ∀ j < xs.length, ∀ k < xs.length, j ≠ k →
      t j + xs.getD j 0 ≤ t k ∨ t k + xs.getD k 0 ≤ t j) :
    ∃ s : List ℕ, s.Sublist xs ∧ s.sum = b := by
  let a := fun j => xs.getD j 0
  let I := List.range xs.length
  let J := I.filter fun j => decide (t j < b)
  have sub : J.Sublist I := List.filter_sublist
  have mem (j : ℕ) : j ∈ J.toFinset ↔ j < xs.length ∧ t j < b := by simp [J, I]
  have rest (j : ℕ) : j ∈ I.toFinset \ J.toFinset ↔ j < xs.length ∧ b ≤ t j := by
    rw [Finset.mem_sdiff, mem, List.mem_toFinset, List.mem_range]
    omega
  have left := FlowShop.capacity (idx := J.toFinset) (t := t) (a := a) (lo := 0)
    (fun _ _ => Nat.zero_le _) (fun j h => early j ((mem j).mp h).1 ((mem j).mp h).2)
    (fun j hj k hk h => sep j ((mem j).mp hj).1 k ((mem k).mp hk).1 h.ne)
  have right := FlowShop.capacity (idx := I.toFinset \ J.toFinset) (t := t) (a := a)
    (fun j h => ((rest j).mp h).2) (fun j h => ends j ((rest j).mp h).1)
    (fun j hj k hk h => sep j ((rest j).mp hj).1 k ((rest k).mp hk).1 h.ne)
  have hIJ : J.toFinset ⊆ I.toFinset := fun _ h =>
    List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp h))
  have balance := Finset.sum_sdiff hIJ (f := a)
  have readback : I.map a = xs := by
    simpa [I, a] using Cslib.Complexity.CookLevin.InitFamily.map_range_getD xs id
  rw [List.sum_toFinset a List.nodup_range, readback, total] at balance
  change (I.toFinset \ J.toFinset).sum a + J.toFinset.sum a = 2 * b at balance
  refine ⟨J.map a, readback ▸ sub.map a, ?_⟩
  rw [← List.sum_toFinset a (sub.nodup List.nodup_range)]
  omega

-- The deadline `2 * b` forces the first-machine operation to lie entirely on one side
-- of time `b`. Conversely, a balanced split fills the two windows, and all zero-time
-- operations can be placed at the opposite endpoints of the schedule.
private theorem shop_iff {xs : List ℕ} {b : ℕ} (total : xs.sum = 2 * b) :
    (WellFormed (shopOfLengths xs b) ∧
      TwoMachineOpenShopTwoDelayValuesFeasible (shopOfLengths xs b)) ↔
      ∃ s : List ℕ, s.Sublist xs ∧ s.sum = b := by
  have wf : WellFormed (shopOfLengths xs b) := by
    simp [WellFormed, TwoMachineFlowShopTwoDelayValues.WellFormed, shopOfLengths]
  rw [and_iff_right wf]
  have job (j : ℕ) (hj : j < xs.length) :
      (xs.map (fun a => (a, 0, b))).getD j (0, 0, 0) = (xs.getD j 0, 0, b) := by simp [hj]
  simp only [TwoMachineOpenShopTwoDelayValuesFeasible, shopOfLengths, List.length_map]
  constructor
  · rintro ⟨t, u, fin, sep, -, lag⟩
    apply splitAtMidpoint total t
    · intro j hj
      simpa only [job j hj] using (fin j hj).1
    · intro j hj h
      have hu := (fin j hj).2
      have hl := lag j hj
      rw [job j hj] at hu hl
      dsimp only at hu hl
      omega
    · intro j hj k hk hne
      simpa only [job j hj, job k hk] using sep j hj k hk hne
  · rintro ⟨s, hs, hb⟩
    obtain ⟨t, -, win, sep⟩ := FlowShop.placeSublist hs (l := 0) (r := b) (b := b)
      (d := 2 * b) le_rfl (by omega) (by omega)
    refine ⟨fun j => t.getD j 0, fun j => if t.getD j 0 < b then 2 * b else 0, ?_, ?_, ?_, ?_⟩
    · intro j hj
      simp only [job j hj]
      have := win j hj
      split <;> omega
    · intro j hj k hk hne
      simp only [job j hj, job k hk]
      exact (lt_or_gt_of_ne hne).elim (sep j hj k hk) (fun h => (sep k hk j hj h).symm)
    · intro j hj k hk _
      simp only [job j hj, job k hk, Nat.add_zero]
      exact le_total _ _
    · intro j hj
      simp only [job j hj]
      have := win j hj
      split <;> omega

/-! ### Writing the list of jobs -/

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap (delimit_append)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)
open FlowShop.Reframe (doubleBits doubleBits_encodeNat)
open Cslib.Complexity.Karp (encodeSS)

-- The delay is already framed. Moving one bit per step from `pending` to `copied`
-- and the output keeps the growth per step bounded by a constant. Once the delay
-- has been copied, the next length frame pays for the whole next job prefix.
private def jobState (pending copied lengths out : List Bool) : List Bool :=
  delimit pending ++ (delimit copied ++ (delimit lengths ++ out))

private def jobPrefix (p : List Bool) :=
  (delimit p ++ [false]).flatMap fun bit => [true, bit]

private def emitShopStep (s : List Bool) : List Bool :=
  let p := firstFrame s
  let c := firstFrame (afterFrame s)
  let xs := firstFrame (afterFrame (afterFrame s))
  let o := afterFrame (afterFrame (afterFrame s))
  if p.isEmpty then
    if xs.isEmpty then jobState [] c [] o
    else jobState c [] (afterFrame xs) (o ++ jobPrefix (firstFrame xs))
  else jobState p.tail (c ++ [p.headD false]) xs (o ++ [p.headD false])

private theorem polyJobPrefix : IsPolyTime jobPrefix := by
  have widen : IsPolyTime (fun x : List Bool => x.flatMap fun b => [true, b]) := by
    convert polyScan (fun (_ : Unit) b => ((), [true, b])) (fun _ => []) () using 1
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simp only [List.flatMap_cons, scan, ih]
  exact (polyAppend polyDelimit (polyConst [false])).comp widen

private theorem polyEmitShopStep : IsPolyTime emitShopStep := by
  have pc := polyAfterFrame.comp polyFirstFrame
  have pr := polyAfterFrame.comp polyAfterFrame
  have px := pr.comp polyFirstFrame
  have po := pr.comp polyAfterFrame
  have pb := (polyHead polyFirstFrame).comp isPolyTime_singleton
  have pn := polyConst []
  exact polyIte (polyFirstFrame.comp polyIsEmpty)
    (polyIte (px.comp polyIsEmpty) (polyPack pn (polyPack pc (polyPack pn po)))
      (polyPack pc (polyPack pn (polyPack (px.comp polyAfterFrame)
        (polyAppend po ((px.comp polyFirstFrame).comp polyJobPrefix))))))
    (polyPack (polyFirstFrame.comp polyTail) (polyPack (polyAppend pc pb)
      (polyPack px (polyAppend po pb))))

private theorem emitShopStep_length (s : List Bool) : (emitShopStep s).length ≤ s.length + 7 := by
  have hp (p : List Bool) : (jobPrefix p).length = 4 * p.length + 4 := by
    have h := congrArg List.length (delimit_append (delimit p ++ [false]) [])
    simp only [List.append_nil, length_delimit, List.length_append, List.length_cons,
      List.length_nil] at h
    unfold jobPrefix
    omega
  have := length_frames s
  have := length_frames (afterFrame s)
  have := length_frames (afterFrame (afterFrame s))
  have := length_frames (firstFrame (afterFrame (afterFrame s)))
  dsimp only [emitShopStep]
  split_ifs <;> simp only [jobState, List.length_append, length_delimit, hp, List.length_tail,
    List.length_cons, List.length_nil] <;> omega

-- Finish a pending suffix, restoring the full template for the next job.
private theorem copyDelay (p c xs o : List Bool) :
    emitShopStep^[p.length] (jobState p c xs o) = jobState [] (c ++ p) xs (o ++ p) := by
  induction p generalizing c o with
  | nil => simp
  | cons b p ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have h : emitShopStep (jobState (b :: p) c xs o) = jobState p (c ++ [b]) xs (o ++ [b]) := by
      simp [emitShopStep, jobState]
    rw [h, ih]
    simp

private theorem emitShopJobs (b : ℕ) (xs : List ℕ) (o : List Bool) (n : ℕ)
    (enough : xs.length * ((delimit (encodeNat b)).length + 1) ≤ n) :
    emitShopStep^[n] (jobState [] (delimit (encodeNat b)) (bitEncode xs) o) =
      jobState [] (delimit (encodeNat b)) [] (o ++ bitEncode (xs.map fun a => (a, 0, b))) := by
  induction xs generalizing o n with
  | nil =>
    have h (c : List Bool) : emitShopStep (jobState [] c [] o) = jobState [] c [] o := by
      simp [emitShopStep, jobState]
    simpa only [List.map_nil, show bitEncode ([] : List ℕ) = [] from rfl,
      show bitEncode ([] : List (ℕ × ℕ × ℕ)) = [] from rfl, List.append_nil] using
      Function.iterate_fixed (h (delimit (encodeNat b))) n
  | cons a xs ih =>
    let d := delimit (encodeNat b)
    have first : emitShopStep (jobState [] d (bitEncode (a :: xs)) o) =
        jobState d [] (bitEncode xs) (o ++ jobPrefix (encodeNat a)) := by
      have ne : (delimit (encodeNat a) ++ bitEncode xs).isEmpty = false := by
        simp [Cslib.Complexity.Karp.SSVerify.delimit_ne_nil]
      rw [bitEncode_cons]
      change emitShopStep (jobState [] d (delimit (encodeNat a) ++ bitEncode xs) o) = _
      simp only [emitShopStep, jobState, firstFrame_delimit, afterFrame_delimit, ne,
        List.isEmpty_nil, ite_true, Bool.false_eq_true, ite_false]
    have frame : jobPrefix (encodeNat a) ++ d = delimit (bitEncode (a, 0, b)) := by
      change _ = delimit (delimit (encodeNat a) ++ ([false] ++ encodeNat b))
      rw [← List.append_assoc, delimit_append]
      rfl
    rw [List.length_cons, Nat.succ_mul] at enough
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le enough
    let m := xs.length * (d.length + 1) + k
    have hn : n = (m + d.length) + 1 := by dsimp [m, d]; omega
    rw [hn, Function.iterate_succ_apply, first, Function.iterate_add_apply, copyDelay,
      List.nil_append, List.append_assoc, frame, ih _ m (Nat.le_add_right _ _), List.map_cons,
      bitEncode_cons, List.append_assoc]

-- A dummy frame at the start of the output supplies a quadratic clock for iteration.
-- Each of the at most `n` jobs needs one step plus at most `n` bits of framed delay.
private def initialJobs (y : List Bool) :=
  jobState [] (delimit (firstFrame y)) (afterFrame y)
    (delimit (List.replicate (y.length * (y.length + 1)) false))

private def jobBits (y : List Bool) :=
  let s := initialJobs y
  let z := emitShopStep^[(bitEncode s).length + 1] s
  afterFrame (afterFrame (afterFrame (afterFrame z)))

private theorem polyJobBits : IsPolyTime jobBits := by
  have pad : IsPolyTime
      (fun y : List Bool => List.replicate (y.length * (y.length + 1)) false) := by
    convert polySize (Polynomial.X * (Polynomial.X + 1)) using 1
    funext y
    rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have start : IsPolyTime initialJobs :=
    polyPack (polyConst []) (polyPack (polyFirstFrame.comp polyDelimit)
      (polyPack polyAfterFrame (pad.comp polyDelimit)))
  have run := polyEmitShopStep.iterate 21 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := emitShopStep_length s
    omega)
  exact (start.comp run).comp ((polyAfterFrame.comp polyAfterFrame).comp
    (polyAfterFrame.comp polyAfterFrame))

private theorem jobBits_spec (xs : List ℕ) (b : ℕ) :
    jobBits (encodeSS xs b) = bitEncode (xs.map fun a => (a, 0, b)) := by
  let y := encodeSS xs b
  let pad := List.replicate (y.length * (y.length + 1)) false
  have init : initialJobs y = jobState [] (delimit (encodeNat b)) (bitEncode xs) (delimit pad) := by
    unfold initialJobs
    rw [show firstFrame y = encodeNat b by simp [y, encodeSS], bitEncode_eq_flatMap]
    simp only [y, encodeSS, afterFrame_delimit, pad]
    rfl
  have enough : xs.length * ((delimit (encodeNat b)).length + 1) ≤
      (bitEncode (initialJobs y)).length + 1 := by
    have h : xs.length ≤ y.length ∧ (delimit (encodeNat b)).length ≤ y.length := by
      have := Cslib.Complexity.Karp.SSVerify.length_le_flatMap xs
      simp only [y, encodeSS, List.length_append]
      omega
    have hd : (delimit (encodeNat b)).length + 1 ≤ y.length + 1 := by omega
    apply (Nat.mul_le_mul h.1 hd).trans
    rw [length_bitEncode_bits]
    simp only [initialJobs, jobState, List.length_append, length_delimit, List.length_replicate]
    omega
  rw [init] at enough
  change jobBits y = _
  dsimp only [jobBits]
  rw [init, emitShopJobs b xs _ _ enough]
  simp only [jobState, afterFrame_delimit]

private def reframeShop (y : List Bool) : List Bool :=
  let p := firstFrame y
  delimit p ++ (delimit p ++ (delimit (jobBits y) ++ doubleBits p))

private theorem polyReframeShop : IsPolyTime reframeShop := by
  have shift : IsPolyTime (fun y => doubleBits (firstFrame y)) := by
    convert polyIte (polyFirstFrame.comp polyIsEmpty) (polyConst [])
      (polyAppend (polyConst [false]) polyFirstFrame) using 1
    funext y
    have eq (p : List Bool) : doubleBits p = if p.isEmpty then [] else [false] ++ p := by
      cases p <;> rfl
    exact eq (firstFrame y)
  exact polyPack polyFirstFrame (polyPack polyFirstFrame (polyPack polyJobBits shift))

private theorem reframeShop_spec (xs : List ℕ) (b : ℕ) :
    reframeShop (encodeSS xs b) = bitEncode (shopOfLengths xs b) := by
  dsimp only [reframeShop]
  rw [jobBits_spec, show firstFrame (encodeSS xs b) = encodeNat b by simp [encodeSS],
    doubleBits_encodeNat]
  rfl

/-- **PARTITION reduces to TWO-MACHINE OPEN SHOP WITH EQUAL DELAYS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Yu (1996), Chapter 2, Appendix, Theorem 5; Brucker and
Knust (classification tables). -/
public theorem partitionDec_polyManyOneRed_twoMachineOpenShopEqualDelays :
    Cslib.Complexity.PolyManyOneRed
      MetaMathlibExt.Complexity.NPComplete.Partition.partitionDec
      twoMachineOpenShopEqualDelaysDec := by
  classical
  have valid := polyDecodable_list polyDecodable_nat (fun x => x)
    ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyIte valid (MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyReframeShop)
    (polyConst []), fun x => ?_⟩
  cases h : bitDecode (α := List ℕ) x with
  | none =>
    simp only [partitionDec, h, Option.isSome_none, Bool.false_eq_true, ite_false]
    rfl
  | some xs =>
    have total : (xs.map (· * 2)).sum = 2 * xs.sum := by
      simpa [Nat.mul_comm] using List.sum_map_mul_right xs id 2
    simp only [partitionDec, h, Option.isSome_some, ite_true, Function.comp_apply,
      reduceToSubsetSum, reframeShop_spec, twoMachineOpenShopEqualDelaysDec, bitDecode_bitEncode]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, shop_iff total,
      feasible_iff_doubled_sublist]

end MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopEqualDelays
