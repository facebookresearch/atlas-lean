/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ParallelMachinesDeadlinesDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Order.Interval.Finset.Nat

/-!
# SAT reduces to parallel machines with deadlines

Reduce via binary PARTITION. Its SUBSET-SUM map already computes the doubled lengths and
original sum in binary. Give every job that sum as deadline and use two machines. Their joint
capacity equals the total work, so a feasible schedule splits the work exactly in half.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ParallelMachinesDeadlines

open Finset

-- Each occurrence occupies its own set of integer time slots, even when lengths repeat.
private theorem half_of_schedule (xs : List ℕ) (d : ℕ) (ht : xs.sum = d * 2)
    (h : ParallelMachinesDeadlinesFeasible (xs.map (fun x => (x, d)), 2)) :
    ∃ S : Finset (Fin xs.length), ∑ j ∈ S, xs.get j = d := by
  obtain ⟨s, -, m, -, hm, hd, hsep⟩ := h
  simp only [List.length_map] at hm hd hsep
  let cpu (j : Fin xs.length) := m.getD j.val 0
  let slots (j : Fin xs.length) := Ico (s.getD j.val 0) (s.getD j.val 0 + xs.get j)
  have job (j : Fin xs.length) :
      (xs.map (fun x => (x, d))).getD j.val (0, 0) = (xs.get j, d) := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]
    rfl
  have disj (i j : Fin xs.length) (hij : i < j) (he : cpu i = cpu j) :
      Disjoint (slots i) (slots j) := by
    have hs := hsep i i.isLt j j.isLt hij he
    rw [job i, job j] at hs
    apply disjoint_left.mpr
    intro t hi hj
    obtain ⟨_, _⟩ := mem_Ico.mp hi
    obtain ⟨_, _⟩ := mem_Ico.mp hj
    omega
  have bound (T : Finset (Fin xs.length)) (he : ∀ i ∈ T, ∀ j ∈ T, cpu i = cpu j) :
      ∑ j ∈ T, xs.get j ≤ d := by
    have hp : (T : Set (Fin xs.length)).PairwiseDisjoint slots := by
      intro i hi j hj hne
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact disj i j hij (he i hi j hj)
      · exact (disj j i hji (he j hj i hi)).symm
    have hsub : T.biUnion slots ⊆ range d := by
      intro t ht'
      obtain ⟨j, -, hj⟩ := mem_biUnion.mp ht'
      have hjd := hd j j.isLt
      rw [job j] at hjd
      exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hj).2 hjd)
    simpa only [card_biUnion hp, slots, Nat.card_Ico, Nat.add_sub_cancel_left, card_range]
      using card_le_card hsub
  let S := univ.filter fun j => cpu j = 0
  have hS (j) : j ∈ S ↔ cpu j = 0 := by simp [S]
  have h₀ := bound S fun i hi j hj => (hS i).mp hi |>.trans ((hS j).mp hj).symm
  have h₁ := bound Sᶜ fun i hi j hj => by
    have hi' := mt (hS i).mpr (mem_compl.mp hi)
    have hj' := mt (hS j).mpr (mem_compl.mp hj)
    have : cpu i < 2 := hm i i.isLt
    have : cpu j < 2 := hm j j.isLt
    omega
  have hsum := sum_add_sum_compl S xs.get
  rw [show ∑ j, xs.get j = xs.sum from Fin.sum_univ_getElem xs] at hsum
  exact ⟨S, by omega⟩

-- Run each side of the partition in list order, with no idle time.
private theorem schedule_of_half (xs : List ℕ) (d : ℕ) (ht : xs.sum = d * 2)
    (S : Finset (Fin xs.length)) (hS : ∑ j ∈ S, xs.get j = d) :
    ParallelMachinesDeadlinesFeasible (xs.map (fun x => (x, d)), 2) := by
  have hC : ∑ j ∈ Sᶜ, xs.get j = d := by
    have hsum := sum_add_sum_compl S xs.get
    rw [show ∑ j, xs.get j = xs.sum from Fin.sum_univ_getElem xs] at hsum
    omega
  let cpu (i : Fin xs.length) : ℕ := if i ∈ S then 0 else 1
  let side (i : Fin xs.length) := if i ∈ S then S else Sᶜ
  let prev (i : Fin xs.length) := (side i).filter (· < i)
  let start (i : Fin xs.length) := ∑ j ∈ prev i, xs.get j
  have own (i) : i ∈ side i := by by_cases hi : i ∈ S <;> simp [side, hi]
  have finish (i) : start i + xs.get i = ∑ j ∈ insert i (prev i), xs.get j := by
    rw [sum_insert (by simp [prev]), add_comm]
  have deadline (i) : start i + xs.get i ≤ d := by
    rw [finish]
    have hs : ∑ j ∈ side i, xs.get j = d := by unfold side; split <;> assumption
    exact (sum_le_sum_of_subset (insert_subset (own i) (filter_subset _ _))).trans hs.le
  have before (i j) (hij : i < j) (he : cpu i = cpu j) : start i + xs.get i ≤ start j := by
    have heq : side i = side j := by
      unfold cpu at he
      unfold side
      split_ifs at he ⊢ <;> rfl
    rw [finish]
    apply sum_le_sum_of_subset
    apply insert_subset
    · exact mem_filter.mpr ⟨heq ▸ own i, hij⟩
    · intro k hk
      obtain ⟨hk, hki⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨heq ▸ hk, hki.trans hij⟩
  refine ⟨List.ofFn start, by simp, List.ofFn cpu, by simp, ?_, ?_, ?_⟩
  · simp only [List.length_map]
    intro j hj
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]
    unfold cpu
    split <;> decide
  · simp only [List.length_map]
    intro j hj
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn,
      List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
    exact deadline ⟨j, hj⟩
  · simp only [List.length_map]
    intro a ha b hb hab he
    rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_ofFn,
      List.getD_eq_getElem _ _ (by simpa using hb), List.getElem_ofFn] at he
    left
    rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_ofFn,
      List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_map,
      List.getD_eq_getElem _ _ (by simpa using hb), List.getElem_ofFn]
    exact before ⟨a, ha⟩ ⟨b, hb⟩ hab he

private theorem schedule_iff (xs : List ℕ) (d : ℕ) (ht : xs.sum = d * 2) :
    ParallelMachinesDeadlinesFeasible (xs.map (fun x => (x, d)), 2) ↔
      ∃ ys : List ℕ, ys.Sublist xs ∧ ys.sum = d := by
  have hh := List.exists_sublist_map_sum_eq_iff (List.finRange xs.length)
    (List.nodup_finRange _) xs.get d
  rw [← List.ofFn_eq_map, List.ofFn_get] at hh
  rw [hh]
  constructor
  · intro h
    obtain ⟨S, hS⟩ := half_of_schedule xs d ht h
    exact ⟨S, fun _ _ => List.mem_finRange _, hS⟩
  · rintro ⟨S, -, hS⟩
    exact schedule_of_half xs d ht S hS

open BitstringEncoding ComplexityTheory Partition
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.Karp.SSVerify (length_le_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polySize polyConst polyDecode polyEncode)

-- The state has three frames: the common deadline, the unprocessed lengths, and the jobs
-- emitted so far. The suffix is scratch space; its contents do not matter.
private def header (d xs acc : List Bool) : List Bool :=
  delimit d ++ delimit xs ++ delimit acc

private def output (s : List Bool) : List Bool := firstFrame (afterFrame (afterFrame s))

-- Keep the state width fixed even on malformed states, as required for bounded iteration.
private def step (s : List Bool) : List Bool :=
  let d := firstFrame s
  let xs := firstFrame (afterFrame s)
  if xs.isEmpty then s else
    let job := delimit (delimit (firstFrame xs) ++ d)
    (header d (afterFrame xs) (output s ++ job) ++ s).take s.length

private theorem polyStep : IsPolyTime step := by
  have hi : IsPolyTime (fun x : List Bool => x) := polyDecode polyEncode
  have hx := polyAfterFrame.comp polyFirstFrame
  have ho : IsPolyTime output := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hj := (polyPack (hx.comp polyFirstFrame) polyFirstFrame).comp polyDelimit
  have h := polyPack polyFirstFrame (polyPack (hx.comp polyAfterFrame)
    (polyPack (polyAppend ho hj) hi))
  -- Zipping with a string of zeros truncates to the old width without changing any bit.
  have ht := (polyPair h (polySize Polynomial.X)).comp ZipXor.isPolyTime_zipWith_xor
  convert polyIte (hx.comp polyIsEmpty) hi ht using 2 with s
  simp only [step, header, Function.comp_apply, Polynomial.eval_X, List.append_assoc]
  split
  · rfl
  · apply List.ext_getElem
    · simp [List.length_zipWith, min_comm]
    · intro i h₁ h₂
      simp only [List.getElem_take, List.getElem_zipWith, List.getElem_replicate, Bool.xor_false]

-- Moving a length frame of size k into the accumulator costs 2k extra bits for reframing,
-- plus four times the deadline's bit length and two separator bits. The pad pays this cost.
private theorem runStep (xs : List ℕ) (d : ℕ) (acc pad : List Bool) (n : ℕ)
    (hn : xs.length ≤ n)
    (hp : 2 * (bitEncode xs).length + xs.length * (4 * (bitEncode d).length + 2) ≤ pad.length) :
    output (step^[n] (header (bitEncode d) (bitEncode xs) acc ++ pad)) =
      acc ++ bitEncode (xs.map fun x => (x, d)) := by
  induction xs generalizing acc pad n with
  | nil =>
    have fixed : step (header (bitEncode d) [] acc ++ pad) =
        header (bitEncode d) [] acc ++ pad := by
      simp [step, header, List.append_assoc]
    change output (step^[n] (header (bitEncode d) [] acc ++ pad)) = acc ++ []
    rw [Function.iterate_fixed fixed]
    simp [output, header, List.append_assoc]
  | cons x xs ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      let acc' := acc ++ delimit (bitEncode (x, d))
      let s := header (bitEncode d) (bitEncode (x :: xs)) acc ++ pad
      let h := header (bitEncode d) (bitEncode xs) acc'
      have room : h.length + (2 * (bitEncode xs).length +
          xs.length * (4 * (bitEncode d).length + 2)) ≤ s.length := by
        have pair : bitEncode (x, d) = delimit (bitEncode x) ++ bitEncode d := rfl
        simp only [s, h, header, acc', pair, bitEncode_cons, List.length_cons, List.length_append,
          length_delimit, Nat.succ_mul] at hp ⊢
        omega
      have next : step s = (h ++ s).take s.length := by
        simp only [step, s, h, acc', header, output, bitEncode_cons, List.append_assoc,
          firstFrame_delimit, afterFrame_delimit]
        rw [List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos (by
          rw [List.length_append, length_delimit]
          omega))]
        rfl
      change output (step^[n + 1] s) = _
      rw [Function.iterate_succ_apply, next, List.take_append, List.take_of_length_le (by omega)]
      rw [ih acc' (s.take (s.length - h.length)) n (by simpa using hn)
        (by rw [List.length_take]; omega)]
      simp only [acc', List.map_cons, bitEncode_cons, List.append_assoc]

-- The input length bounds the number of jobs and the lengths of both input fields.
private def initial (x : List Bool) : List Bool :=
  let n := x.length
  header (firstFrame x) (afterFrame x) [] ++ List.replicate (2 * n + n * (4 * n + 2)) false

private def attachDeadlines (x : List Bool) : List Bool :=
  let s := initial x
  delimit (output (step^[(bitEncode s).length + 1] s)) ++ bitEncode (2 : ℕ)

open Polynomial in
private theorem polyAttachDeadlines : IsPolyTime attachDeadlines := by
  have hi : IsPolyTime initial := by
    have pad := polySize (C 2 * X + X * (C 4 * X + C 2))
    unfold initial
    simpa only [header, List.append_assoc, eval_add, eval_mul, eval_C, eval_X] using
      polyPack polyFirstFrame (polyPack polyAfterFrame (polyPack (polyConst []) pad))
  have ht := polyStep.iterate 0 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold step
    dsimp only
    split
    · exact le_rfl
    · rw [List.length_take]; omega
  have ho : IsPolyTime output := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  exact polyPack ((hi.comp ht).comp ho) (polyConst (bitEncode (2 : ℕ)))

private theorem attachDeadlines_encode (xs : List ℕ) (d : ℕ) :
    attachDeadlines (encodeSS xs d) = bitEncode (xs.map (fun x => (x, d)), (2 : ℕ)) := by
  let x := delimit (bitEncode d) ++ bitEncode xs
  have he : encodeSS xs d = x := by
    unfold x
    rw [bitEncode_eq_flatMap]
    rfl
  let pad := List.replicate (2 * x.length + x.length * (4 * x.length + 2)) false
  have hi : initial x = header (bitEncode d) (bitEncode xs) [] ++ pad := by
    simp only [initial, pad, x, firstFrame_delimit, afterFrame_delimit]
  have hc : xs.length ≤ (bitEncode xs).length := by
    rw [bitEncode_eq_flatMap]
    exact length_le_flatMap xs
  have hn : xs.length ≤ (bitEncode (initial x)).length + 1 := by
    rw [length_bitEncode_bits, hi]
    simp only [header, List.length_append, length_delimit]
    omega
  have hp : 2 * (bitEncode xs).length + xs.length * (4 * (bitEncode d).length + 2) ≤
      pad.length := by
    simp only [pad, List.length_replicate]
    have hx : x.length = 2 * (bitEncode d).length + 1 + (bitEncode xs).length := by
      simp only [x, List.length_append, length_delimit]
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))
  rw [he]
  change delimit (output (step^[(bitEncode (initial x)).length + 1] (initial x))) ++ _ = _
  have hr := runStep xs d [] pad _ hn hp
  rw [← hi, List.nil_append] at hr
  rw [hr]
  rfl

/-- **SAT reduces to PARALLEL MACHINES WITH DEADLINES.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), PARALLEL MACHINE SCHEDULING WITH DEADLINES. -/
public theorem satDec_polyManyOneRed_parallelMachinesDeadlines :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec parallelMachinesDeadlinesDec := by
  refine (partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans ?_
  -- Malformed PARTITION strings must reject, not turn into an empty list of jobs.
  have valid := polyDecodable_list polyDecodable_nat (fun x => x) (polyDecode polyEncode)
  refine ⟨_, polyIte valid (MembershipMachine.isPolyTime_reduceToSubsetSum.comp
    polyAttachDeadlines) (polyConst []), ?_⟩
  intro x
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    have bad : parallelMachinesDeadlinesDec [] = false := rfl
    simp [partitionDec, hx, bad]
  | some xs =>
    have ht : (xs.map (· * 2)).sum = xs.sum * 2 := by
      simpa using List.sum_map_mul_right xs id 2
    rw [Bool.eq_iff_iff]
    simp only [partitionDec, reduceToSubsetSum, Function.comp_apply, hx, Option.isSome_some,
      ite_true, attachDeadlines_encode, parallelMachinesDeadlinesDec, bitDecode_bitEncode,
      decide_eq_true_eq, schedule_iff _ _ ht, feasible_iff_doubled_sublist]

end MetaMathlibExt.Complexity.NPComplete.ParallelMachinesDeadlines
