/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedLateJobsDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# SAT reduces to the three-machine robot flow shop with weighted late jobs

`satDec_polyManyOneRed_robotFlowShopThreeMachinesWeightedLateJobs` reduces via PARTITION.
Each doubled entry is both a first transport duration and a weight. The second transport
takes no time. The common due date allows the original sum in robot time and three more
units for the machine operations. Thus the on-time jobs and the late jobs must each have
exactly half the total weight.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedLateJobs

open Finset RobotFlowShopThreeMachinesWeightedTardiness

private def task (due x : ℕ) : ℕ × ℕ × ℕ × ℕ := (x, 0, due, x)

-- Put selected positive jobs first. Reserving one tick even for an empty transport
-- ensures strictly increasing start and finish times on the machines.
private theorem timetable {n : ℕ} (w : Fin n → ℕ) (S : Finset (Fin n)) :
    ∃ t : Fin n → ℕ,
      (∀ i j, i ≠ j → t i + max (w i) 1 ≤ t j ∨ t j + max (w j) 1 ≤ t i) ∧
      ∀ i ∈ S, 0 < w i → t i + max (w i) 1 ≤ ∑ j ∈ S, w j := by
  let rank (i : Fin n) := if i ∈ S ∧ 0 < w i then i.val else n + i.val
  let before (i : Fin n) := univ.filter fun j => rank j < rank i
  let len (i : Fin n) := max (w i) 1
  let t (i : Fin n) := ∑ j ∈ before i, len j
  have ends (i) : t i + len i = ∑ j ∈ insert i (before i), len j := by
    rw [sum_insert (by simp [before]), add_comm]
  have ordered (i j) (h : rank i < rank j) : t i + len i ≤ t j := by
    rw [ends]
    apply sum_le_sum_of_subset
    intro k hk
    rw [mem_insert] at hk
    exact mem_filter.mpr ⟨mem_univ _, hk.elim (fun e => e ▸ h)
      (fun e => (mem_filter.mp e).2.trans h)⟩
  refine ⟨t, ?_, ?_⟩
  · intro i j hij
    have ne : rank i ≠ rank j := by
      unfold rank
      split_ifs <;> omega
    exact (lt_or_gt_of_ne ne).imp (ordered i j) (ordered j i)
  · intro i hi hp
    have small (j) (hj : j ∈ insert i (before i)) : j ∈ S ∧ 0 < w j := by
      rcases mem_insert.mp hj with rfl | hj
      · exact ⟨hi, hp⟩
      have h := (mem_filter.mp hj).2
      simp only [rank, ite_eq_left (And.intro hi hp)] at h
      by_contra he
      rw [ite_eq_right he] at h
      omega
    change t i + len i ≤ _
    rw [ends]
    have he : ∑ j ∈ insert i (before i), len j = ∑ j ∈ insert i (before i), w j :=
      sum_congr rfl fun j hj => max_eq_left (small j hj).2
    rw [he]
    exact sum_le_sum_of_subset fun j hj => (small j hj).1

private theorem shop_iff (I : RobotFlowShopThreeMachinesWeightedTardinessInstance)
    (d : ℕ) (w : Job I → ℕ) (hjob : ∀ i, I.1.get i = task (d + 3) (w i))
    (hK : I.2 = d) (ht : ∑ i, w i = d * 2) :
    RobotFlowShopThreeMachinesWeightedLateJobsFeasible I ↔
      ∃ S : Finset (Job I), ∑ i ∈ S, w i = d := by
  unfold RobotFlowShopThreeMachinesWeightedLateJobsFeasible IsRobotSchedule
  simp only [hjob, task, hK, Nat.add_zero]
  constructor
  · rintro ⟨a, b, c, e, f, ⟨ho, _, _, _, hd, _, _⟩, hc⟩
    let L := univ.filter fun i => d + 3 < f i + 1
    let slots (i) := Ico (b i) (b i + w i)
    have hs : Lᶜ.biUnion slots ⊆ Ico 1 (d + 1) := by
      intro u hu
      obtain ⟨i, hi, hu⟩ := mem_biUnion.mp hu
      have hon := mem_compl.mp hi
      simp only [L, mem_filter, mem_univ, true_and] at hon
      obtain ⟨_, _, _, _⟩ := ho i
      obtain ⟨_, _⟩ := mem_Ico.mp hu
      exact mem_Ico.mpr (by omega)
    have hp : (↑(Lᶜ) : Set (Job I)).PairwiseDisjoint slots := fun i _ j _ => hd i j
    have hb := card_le_card hs
    rw [card_biUnion hp] at hb
    simp only [slots, Nat.card_Ico, Nat.add_sub_cancel_left, Nat.add_sub_cancel] at hb
    have hsum := sum_add_sum_compl L w
    change ∑ i ∈ L, w i ≤ d at hc
    exact ⟨Lᶜ, by omega⟩
  · rintro ⟨S, hS⟩
    obtain ⟨t, sep, early⟩ := timetable w S
    let stop (i) := t i + max (w i) 1
    have distinct (i j) (h : i ≠ j) : t i ≠ t j ∧ stop i ≠ stop j := by
      unfold stop
      specialize sep i j h
      omega
    refine ⟨t, fun i => t i + 1, fun i => stop i + 1, fun i => stop i + 2,
      fun i => stop i + 2, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i
      dsimp only [stop]
      omega
    · exact fun i j h => Classical.byContradiction fun ne => (distinct i j ne).1 h
    · exact fun i j h => Classical.byContradiction fun ne =>
        (distinct i j ne).2 (Nat.add_right_cancel h)
    · exact fun i j h => Classical.byContradiction fun ne =>
        (distinct i j ne).2 (Nat.add_right_cancel h)
    · intro i j hij
      dsimp only
      apply disjoint_left.mpr
      intro u hu hv
      obtain ⟨_, _⟩ := mem_Ico.mp hu
      obtain ⟨_, _⟩ := mem_Ico.mp hv
      specialize sep i j hij
      omega
    · simp
    · simp
    · have hc := sum_add_sum_compl S w
      refine le_trans (b := ∑ i ∈ Sᶜ, w i) ?_ (by omega)
      rw [← sum_filter_of_ne (p := fun i => i ∉ S) ?_]
      · exact sum_le_sum_of_subset fun i hi => mem_compl.mpr (mem_filter.mp hi).2
      · intro i hi hn hmem
        have hlate := (mem_filter.mp hi).2
        have := early i hmem (Nat.pos_of_ne_zero hn)
        exact (Nat.not_lt_of_ge (Nat.add_le_add_right (this.trans_eq hS) 3)) hlate

private theorem tasks_correct (xs : List ℕ) (d : ℕ) (ht : xs.sum = d * 2) :
    RobotFlowShopThreeMachinesWeightedLateJobsFeasible (xs.map (task (d + 3)), d) ↔
      ∃ ys : List ℕ, ys.Sublist xs ∧ ys.sum = d := by
  let jobs := xs.map (task (d + 3))
  let w (i : Fin jobs.length) := (jobs.get i).1
  have fields (i : Fin jobs.length) : jobs.get i = task (d + 3) (w i) := by
    simp [w, jobs, task]
  have entries : (List.finRange jobs.length).map w = xs := by
    change (List.finRange jobs.length).map (Prod.fst ∘ jobs.get) = _
    rw [← List.map_map, ← List.ofFn_eq_map, List.ofFn_get]
    simp [jobs, List.map_map, Function.comp_def, task]
  have total : ∑ i, w i = d * 2 := by
    rw [← ht, ← entries, ← List.ofFn_eq_map, List.sum_ofFn]
  rw [shop_iff (jobs, d) d w fields rfl total]
  have h := List.exists_sublist_map_sum_eq_iff (List.finRange jobs.length)
    (List.nodup_finRange _) w d
  rw [entries] at h
  simpa only [List.mem_finRange, implies_true, true_and] using h.symm

open BitstringEncoding ComplexityTheory Partition Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open Cslib.Complexity.Karp (encodeSS)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode polySize)

private abbrev Tape := List Bool

-- The first frame accumulates the output. The next two contain the unprocessed
-- weights and the common due date. Bits after the third frame are unused space.
private def record (out todo due : Tape) : Tape :=
  delimit out ++ (delimit todo ++ delimit due)

private def emit (s : Tape) : Tape :=
  let rest := afterFrame s
  let todo := firstFrame rest
  let due := firstFrame (afterFrame rest)
  let x := firstFrame todo
  let fields := delimit x ++ (delimit [] ++ (delimit due ++ x))
  record (firstFrame s ++ delimit fields) (afterFrame todo) due

private def advance (s : Tape) : Tape :=
  if (firstFrame (afterFrame s)).isEmpty then s else (emit s ++ s).take s.length

private theorem polyAdvance : IsPolyTime advance := by
  have self : IsPolyTime (fun s : Tape => s) := polyDecode polyEncode
  have todo := polyAfterFrame.comp polyFirstFrame
  have due := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have x := todo.comp polyFirstFrame
  have fields := polyPack x (polyPack (polyConst []) (polyPack due x))
  have write : IsPolyTime emit :=
    polyPack (polyAppend polyFirstFrame (fields.comp polyDelimit))
      (polyPack (todo.comp polyAfterFrame) (due.comp polyDelimit))
  -- XOR against a row of zeros implements truncation at the input width.
  have trunc := (polyPair (polyAppend write self) (polySize Polynomial.X)).comp
    ZipXor.isPolyTime_zipWith_xor
  refine polyIte (h := fun s => (emit s ++ s).take s.length)
    (todo.comp polyIsEmpty) self ?_
  convert trunc using 2 with s
  simp only [Function.comp_apply, Polynomial.eval_X]
  apply List.ext_getElem
  · simp [List.length_zipWith]
  · intro i hi hj
    simp only [List.getElem_take, List.getElem_zipWith, List.getElem_replicate, Bool.xor_false]

-- A job has two copies of the weight, a zero, and a copy of the due date.
private theorem task_code (D x : ℕ) :
    bitEncode (task D x) =
      delimit (bitEncode x) ++ (delimit [] ++ (delimit (bitEncode D) ++ bitEncode x)) := rfl

private def space (D : ℕ) (xs : List ℕ) : ℕ :=
  4 * (bitEncode xs).length + xs.length * (8 * (bitEncode D).length + 8)

private theorem emit_one (D x : ℕ) (xs : List ℕ) (out pad : Tape)
    (h : space D (x :: xs) ≤ pad.length) :
    ∃ pad' : Tape, space D xs ≤ pad'.length ∧
      advance (record out (bitEncode (x :: xs)) (bitEncode D) ++ pad) =
        record (out ++ delimit (bitEncode (task D x))) (bitEncode xs) (bitEncode D) ++ pad' := by
  let s := record out (bitEncode (x :: xs)) (bitEncode D) ++ pad
  let r := record (out ++ delimit (bitEncode (task D x))) (bitEncode xs) (bitEncode D)
  have fit : r.length + space D xs ≤ s.length := by
    simp only [r, s, record, space, task_code, bitEncode_cons, List.length_cons,
      List.length_append, length_delimit, List.length_nil, Nat.succ_mul] at h ⊢
    omega
  have he : emit s = r := by
    simp only [emit, r, s, record, bitEncode_cons, task_code, List.append_assoc,
      firstFrame_delimit, afterFrame_delimit]
  have more : (firstFrame (afterFrame s)).isEmpty = false := by
    simp only [s, record, List.append_assoc, afterFrame_delimit, firstFrame_delimit]
    apply List.isEmpty_eq_false_iff.mpr
    apply List.ne_nil_of_length_pos
    rw [bitEncode_cons, List.length_append, length_delimit]
    omega
  refine ⟨s.take (s.length - r.length), by rw [List.length_take]; omega, ?_⟩
  change advance s = r ++ _
  rw [advance, more, ite_eq_right (by decide), he, List.take_append,
    List.take_of_length_le (by omega)]

private theorem collect (D : ℕ) (xs : List ℕ) (out pad : Tape) (n : ℕ)
    (hn : xs.length ≤ n) (hp : space D xs ≤ pad.length) :
    firstFrame (advance^[n] (record out (bitEncode xs) (bitEncode D) ++ pad)) =
      out ++ bitEncode (xs.map (task D)) := by
  induction xs generalizing n out pad with
  | nil =>
    have done : advance (record out [] (bitEncode D) ++ pad) =
        record out [] (bitEncode D) ++ pad := by
      simp [advance, record, List.append_assoc]
    change firstFrame (advance^[n] (record out [] (bitEncode D) ++ pad)) = out ++ []
    rw [Function.iterate_fixed done, record, List.append_assoc, firstFrame_delimit]
    simp
  | cons x xs ih =>
    obtain ⟨p, hsize, he⟩ := emit_one D x xs out pad hp
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [Function.iterate_succ_apply, he, ih _ p n (by simpa using hn) hsize]
      rw [List.map_cons, bitEncode_cons, List.append_assoc]

-- Allocate room for the output before iterating. This also gives at least one
-- iteration per input entry, since even an empty payload uses a delimiter.
private def padding (s : Tape) : Tape :=
  List.replicate (4 * s.length + s.length * (8 * s.length + 8)) false

private def run (s : Tape) : Tape :=
  let u := s ++ padding s
  firstFrame (advance^[(bitEncode u).length + 1] u)

open Polynomial in
private theorem polyRun : IsPolyTime run := by
  have size : IsPolyTime padding := by
    convert polySize (C 4 * X + X * (C 8 * X + C 8)) using 2 with s
    simp only [padding, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
  have width (s : Tape) : (bitEncode (advance s)).length ≤ (bitEncode s).length + 0 := by
    rw [length_bitEncode_bits, length_bitEncode_bits, Nat.add_zero]
    apply Nat.mul_le_mul_left
    unfold advance
    split
    · exact le_rfl
    · rw [List.length_take]
      exact min_le_left _ _
  have self : IsPolyTime (fun s : Tape => s) := polyDecode polyEncode
  exact ((polyAppend self size).comp (polyAdvance.iterate 0 width)).comp polyFirstFrame

private theorem run_record (D : ℕ) (xs : List ℕ) :
    run (record [] (bitEncode xs) (bitEncode D)) = bitEncode (xs.map (task D)) := by
  let s := record [] (bitEncode xs) (bitEncode D)
  have count := length_le_length_flatten_delimit (xs.map (bitEncode (α := ℕ)))
  change (xs.map bitEncode).length ≤ (bitEncode xs).length at count
  rw [List.length_map] at count
  have bounds : (bitEncode xs).length ≤ s.length ∧ (bitEncode D).length ≤ s.length := by
    simp only [s, record, List.length_append, length_delimit]
    omega
  have fits : space D xs ≤ (padding s).length := by
    rw [padding, List.length_replicate, space]
    exact Nat.add_le_add (Nat.mul_le_mul_left 4 bounds.1)
      (Nat.mul_le_mul (count.trans bounds.1) (by omega))
  have steps : xs.length ≤ (bitEncode (s ++ padding s)).length + 1 := by
    rw [length_bitEncode_bits, List.length_append]
    omega
  exact collect D xs [] (padding s) _ steps fits

-- Add three unit operations to the weight bound to obtain the common due date.
private def assemble (s : Tape) : Tape :=
  let due := encodeNat (decodeNat (firstFrame s) + 3)
  delimit (run (record [] (afterFrame s) due)) ++ firstFrame s

private theorem polyAssemble : IsPolyTime assemble := by
  have add : IsPolyTime (fun s => encodeNat (decodeNat (firstFrame s) + 3)) := by
    simpa only [decode_encodeNat] using polyEncodeAdd polyFirstFrame (polyConst (encodeNat 3))
  have init := polyPack (polyConst []) (polyPack polyAfterFrame (add.comp polyDelimit))
  exact polyPack (init.comp polyRun) polyFirstFrame

private theorem assemble_eq (xs : List ℕ) (d : ℕ) :
    assemble (encodeSS xs d) = bitEncode (xs.map (task (d + 3)), d) := by
  have code : encodeSS xs d = delimit (encodeNat d) ++ bitEncode xs := by
    rw [bitEncode_eq_flatMap]
    rfl
  rw [code, assemble]
  simp only [firstFrame_delimit, afterFrame_delimit, decode_encodeNat]
  change delimit (run (record [] (bitEncode xs) (bitEncode (d + 3)))) ++ bitEncode d = _
  rw [run_record]
  rfl

-- On valid input the PARTITION membership machine writes the total first,
-- followed by the doubled entries. On invalid input return a missing first frame.
private def transform (s : Tape) : Tape :=
  if (bitDecode (α := List ℕ) s).isSome then assemble (reduceToSubsetSum s) else []

private theorem polyTransform : IsPolyTime transform := by
  have self : IsPolyTime (fun s : Tape => s) := polyDecode polyEncode
  exact polyIte (polyDecodable_list polyDecodable_nat _ self)
    (MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyAssemble) (polyConst [])

private theorem transform_correct (s : Tape) :
    partitionDec s = robotFlowShopThreeMachinesWeightedLateJobsDec (transform s) := by
  classical
  cases h : bitDecode (α := List ℕ) s with
  | none =>
    rw [partitionDec, transform, h]
    rfl
  | some xs =>
    have total : (xs.map (· * 2)).sum = xs.sum * 2 := by
      simpa using List.sum_map_mul_right xs id 2
    simp only [partitionDec, transform, reduceToSubsetSum, h, Option.isSome_some,
      ite_true, assemble_eq, robotFlowShopThreeMachinesWeightedLateJobsDec, bitDecode_bitEncode]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, tasks_correct _ _ total]
    exact feasible_iff_doubled_sublist xs

/-- **SAT reduces to ROBOT FLOW SHOP, WEIGHTED NUMBER OF LATE JOBS `F3;R1|p_ij=1;t_ik|Σw_iU_i`.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Knust (1999), as recorded by Brucker and Knust; Hurink and
Knust (2001) for the model. -/
public theorem satDec_polyManyOneRed_robotFlowShopThreeMachinesWeightedLateJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec robotFlowShopThreeMachinesWeightedLateJobsDec
    := by
  have h := partition_npComplete.2 Cslib.CookLevin.satDec
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  exact h.trans ⟨transform, polyTransform, transform_correct⟩

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedLateJobs
