/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeReleaseDatesDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MultiprocessorScheduling
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SAT reduces to two-processor scheduling with task sizes and release dates

We reduce through PARTITION. Each entry `a` gives a task of length `2a` using one processor
and released at time zero. With deadline the original total, a feasible schedule is equivalent
to packing the doubled entries into two bins of that capacity. This argument needs neither
positive lengths nor a positive deadline.

Source: derived here using `BinPacking.two_bins` and
`MultiprocessorScheduling.feasible_iff_binPackingFeasible`. The historical credit in the
statement is to Lee and Cai (1999) via the Brucker-Knust classification (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeReleaseDates

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.PolynomialEncoding.StreamScan

/-- On a bit string decoding as a list of natural numbers, encode the scheduling instance with
one task `(2a, 1, 0)` per entry `a` in list order and deadline the sum of the entries. On a
decoding failure, return the empty bit string. -/
@[expose] public def reduceFromPartition (x : List Bool) : List Bool :=
  match bitDecode (α := List ℕ) x with
  | some as => bitEncode ((as.map (fun a => (a * 2, 1, 0)), as.sum) :
      TwoProcessorTaskSizeReleaseDatesInstance)
  | none => []

open MultiprocessorScheduling in
private theorem feasible_unitSize_zeroRelease (ps : List ℕ) (D : ℕ) :
    TwoProcessorTaskSizeReleaseDatesFeasible (ps.map (fun p => (p, 1, 0)), D) ↔
      MultiprocessorSchedulingFeasible (ps, 2, D) := by
  simp only [TwoProcessorTaskSizeReleaseDatesFeasible, MultiprocessorSchedulingFeasible,
    MultiprocessorScheduling.Task, running, taskLength, List.get_eq_getElem, List.getElem_map,
    Nat.zero_le, true_and, Finset.sum_const, smul_eq_mul, mul_one]
  -- Remove the index bounds from the lookups before identifying the two index types.
  simp only [List.getElem_eq_getD 0]
  rw [List.length_map]
  exact exists_congr fun _ => and_comm

private theorem reduceFromPartition_correct (x : List Bool) :
    Partition.partitionDec x = twoProcessorTaskSizeReleaseDatesDec (reduceFromPartition x) := by
  classical
  cases hx : bitDecode (α := List ℕ) x with
  | none => rw [Partition.partitionDec, reduceFromPartition, hx]; rfl
  | some as =>
    have hf := (feasible_unitSize_zeroRelease (as.map (· * 2)) as.sum).trans
      ((MultiprocessorScheduling.feasible_iff_binPackingFeasible _ _ (by decide)).trans
        (BinPacking.two_bins as))
    simp only [List.map_map, Function.comp_def] at hf
    simp [Partition.partitionDec, reduceFromPartition, hx, twoProcessorTaskSizeReleaseDatesDec,
      WellFormed, hf]

-- The PARTITION machine emits a framed total followed by framed doubled entries. Within each
-- entry, frame the length again and append the encoding of the size and release date.
private theorem isPolyTime_reduceFromPartition : IsPolyTime reduceFromPartition := by
  let step (_ : Unit) (b : Bool) := ((), [true, b])
  let finish (_ : Unit) := false :: bitEncode ((1, 0) : ℕ × ℕ)
  have task (p : List Bool) : scan step finish () p = delimit p ++ bitEncode ((1, 0) : ℕ × ℕ) := by
    induction p with
    | nil => rfl
    | cons b p ih => simp [scan, step, ih, delimit]
  have frames (ps : List ℕ) :
      frameMap step finish () (ps.flatMap fun p => delimit (Computability.encodeNat p)) =
        bitEncode (ps.map fun p => (p, (1 : ℕ), (0 : ℕ))) := by
    change _ = (((ps.map fun p => (p, (1 : ℕ), (0 : ℕ))).map bitEncode).map delimit).flatten
    simpa only [List.map_map, Function.comp_def, task, List.flatMap_def] using!
      frameMap_frames step finish () (ps.map Computability.encodeNat)
  -- Guard the original input: the machine's fallback `noSS` has no items and would give a
  -- feasible empty schedule rather than a no-instance.
  have hinput := polyDecodable_list polyDecodable_nat id ⟨Turing.idComputableInPolyTime _⟩
  have hout := Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp
    (polyPack (polyAfterFrame.comp (polyFrameMap step finish ())) polyFirstFrame)
  convert polyIte hinput hout (KeyTheorems.PHCollapse.polyConst []) using 1
  funext x
  cases hx : bitDecode (α := List ℕ) x with
  | none => simp [reduceFromPartition, hx]
  | some as =>
    simp only [reduceFromPartition, hx, id_eq, Option.isSome_some, ↓reduceIte,
      Function.comp_apply, Partition.reduceToSubsetSum, Cslib.Complexity.Karp.encodeSS,
      afterFrame_delimit, firstFrame_delimit, frames, List.map_map, Function.comp_def]
    rfl

/-- **SAT reduces to TWO-PROCESSOR TASKS WITH RELEASE DATES `P2|r_i;size_i|Cmax`.** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Lee and Cai (1999), as recorded in the Brucker-Knust
classification. -/
public theorem satDec_polyManyOneRed_twoProcessorTaskSizeReleaseDates :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorTaskSizeReleaseDatesDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨reduceFromPartition, isPolyTime_reduceFromPartition, reduceFromPartition_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeReleaseDates
