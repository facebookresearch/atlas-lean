/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConstrainedSequencingToMinimizeTardyTaskWeightDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Subperm

/-!
# Constrained sequencing to minimize tardy task weight is NP-complete

A certificate gives the order of the jobs. Two passes over the jobs in that order compute
both objectives: one sums weights of late jobs, the other counts on-time jobs in the subset.

For hardness, insert a unit job and require just this job to be on time. The unconstrained
problem allows zeros. With `n` jobs including the new one, multiply the old data by `n + 1`,
then add one to processing times and weights and `n` to deadlines and the bound. Any prefix
picks up at most `n` extra units of time and penalty, so each old job's lateness test and
the total penalty test give the same answers as before.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConstrainedSequencingToMinimizeTardyTaskWeight

open WeightedTardyJobs BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop PolyRaw
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

private abbrev Job := ℕ × ℕ × ℕ
private abbrev Input := ConstrainedSequencingInstance
private abbrev Plan := Input × List ℕ

private theorem sourceCanonical : PolyCanonical WeightedTardyJobsInstance :=
  polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod polyCanonical_nat polyCanonical_nat))) polyCanonical_nat

private theorem sourceDecodable : PolyDecodable WeightedTardyJobsInstance :=
  polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat))) polyDecodable_nat

/-! ### Checking an order -/

-- Produce a marker for each failed check and test that the marker list is empty.
private theorem rawAll {α β : Type} [encA : BitstringEncoding α] [encB : BitstringEncoding β]
    {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun z : α × β => p z.1 z.2) : PolyRaw fun a => (l a).all (p a) := by
  have hm := listFlatMap (f := fun a b => if p a b then [] else [false]) hl
    (hp.ite nil (const [false]))
  refine (((hm.comp length).pair (const 0)).comp natEq).congr fun a => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff,
    List.all_eq_true]
  simp

private theorem rawMem : PolyRaw fun z : ℕ × List ℕ => decide (z.1 ∈ z.2) := by
  have h := rawAll (l := fun z : ℕ × List ℕ => z.2)
    (p := fun z j => !decide (z.1 = j)) snd
    (boolOp (fun a _ => !a) (((fst.comp fst).pair snd).comp natEq) (const false))
  refine (boolOp (fun a _ => !a) h (const false)).congr fun z => ?_
  rw [Bool.eq_iff_iff]
  simp [← Bool.not_eq_true, List.all_eq_true]

-- After taking at most one element, append the default so the first frame always exists.
private theorem rawJob : PolyRaw fun z : List Job × ℕ => z.1.getD z.2 (0, 0, 0) := by
  obtain ⟨f, hf, he⟩ := (dropTakeOne (β := Job)).append (const [(0, 0, 0)])
  refine ⟨_, hf.comp polyFirstFrame, fun z => ?_⟩
  simp only [Function.comp_apply, he, List.take_one, List.head?_drop, List.getD_eq_getElem?_getD]
  cases z.1[z.2]? <;> simp only [Option.toList_none, Option.toList_some, List.nil_append,
    List.cons_append, encode_cons, firstFrame_delimit, Option.getD_none, Option.getD_some]

private def tallyStep (late : Bool) (s : ℕ × ℕ) (j : Job) : ℕ × ℕ :=
  let t := s.1 + j.1
  (t, s.2 + if decide (j.2.1 < t) == late then j.2.2 else 0)

private theorem rawStep (late : Bool) :
    PolyRaw fun z : (ℕ × ℕ) × Job => tallyStep late z.1 z.2 := by
  have s : PolyRaw (fun z : (ℕ × ℕ) × Job => z.1) := fst
  have j : PolyRaw (fun z : (ℕ × ℕ) × Job => z.2) := snd
  have t := (s.comp fst).natAdd (j.comp fst)
  have test := boolOp (· == ·) (((j.comp snd_fst).pair t).comp natLt) (const late)
  exact t.pair ((s.comp snd).natAdd (test.ite (j.comp snd_snd) (const 0)))

-- Each frame pays for the growth in both binary sums, including their carry bits.
private theorem tallyBound (late : Bool) (s : ℕ × ℕ) (js : List Job) :
    (bitEncode (js.foldl (tallyStep late) s)).length ≤
      (bitEncode s).length + (bitEncode js).length := by
  induction js generalizing s with
  | nil => simp
  | cons j js ih =>
    have add (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
      have h := Cslib.Complexity.Karp.SSVerify.length_addB false
        (Computability.encodeNat a) (Computability.encodeNat b)
      simpa only [Cslib.Complexity.Karp.SSVerify.addB_encodeNat, Bool.toNat_false,
        Nat.add_zero, BinaryNatEncoding.length_encodeNat] using h
    rw [List.foldl_cons, encode_cons, List.length_append, length_delimit]
    apply (ih _).trans
    rw [BinaryNatEncoding.bitEncode_pair_nat_length, BinaryNatEncoding.bitEncode_pair_nat_length,
      encode_prod j, List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    have ht := add s.1 j.1
    have hw : (tallyStep late s j).2.size ≤ s.2.size + j.2.2.size + 1 := by
      simp only [tallyStep]
      split
      · exact add _ _
      · simp only [Nat.add_zero]
        omega
    change 2 * (s.1 + j.1).size + (tallyStep late s j).2.size + 1 + (bitEncode js).length ≤ _
    omega

private theorem rawTally (late : Bool) :
    PolyRaw fun js : List Job => (js.foldl (tallyStep late) (0, 0)).2 := by
  have h := PolyRaw.foldl (rawStep late) Polynomial.X fun c l => by
    rw [Polynomial.eval_X, encode_pair c l, List.length_append, length_delimit]
    apply (tallyBound late c l).trans
    omega
  exact (((const (0, 0)).pair PolyRaw.id).comp h).comp snd

private theorem rawWeight : PolyRaw fun z : Plan => WeightedTardy z.1.1.1 z.2 := by
  have jobs : PolyRaw (fun z : Plan => z.1.1.1) := (fst.comp fst).comp fst
  have h := listMap (h := fun z : Plan => z.2)
    (f := fun z k => z.1.1.1.getD k (0, 0, 0)) snd (((fst.comp jobs).pair snd).comp rawJob)
  refine (h.comp (rawTally true)).congr fun z => ?_
  rw [List.foldl_map, WeightedTardy]
  congr 2
  funext s k
  simp [tallyStep, WeightedTardyStep]

private theorem rawCount : PolyRaw fun z : Plan => onTimeInS z.1.1.1 z.1.2.1 z.2 := by
  let tagged (z : Plan) (k : ℕ) : Job :=
    let t := z.1.1.1.getD k (0, 0, 0)
    (t.1, t.2.1, if k ∈ z.1.2.1 then 1 else 0)
  have h : PolyRaw (fun p : Plan × ℕ => tagged p.1 p.2) := by
    have z : PolyRaw (fun p : Plan × ℕ => p.1.1) := fst.comp fst
    have t := (((z.comp fst).comp fst).pair snd).comp rawJob
    have m := (snd.pair (z.comp snd_fst)).comp rawMem
    exact (t.comp fst).pair ((t.comp snd_fst).pair
      ((m.ite (const 1) (const 0)).congr fun _ => by simp))
  refine ((listMap (f := tagged) snd h).comp (rawTally false)).congr fun z => ?_
  rw [List.foldl_map, onTimeInS]
  congr 2
  funext s k
  simp [tallyStep, tagged, onTimeStep, ← ite_and, and_comm]

private def check (z : Plan) : Bool :=
  let i := z.1
  let js := i.1.1
  let positive := js.all fun j => decide (0 < j.1) && decide (0 < j.2.1) && decide (0 < j.2.2)
  let valid := i.2.1.all fun k => decide (k < js.length)
  let cover := (List.range js.length).all fun k => decide (k ∈ z.2)
  let wf := positive && decide (0 < i.1.2) && valid && decide (0 < i.2.2)
  let perm := decide (z.2.length = js.length) && cover
  wf && perm && !decide (i.1.2 < WeightedTardy js z.2) && !decide (onTimeInS js i.2.1 z.2 < i.2.2)

private theorem rawCheck : PolyRaw check := by
  have i : PolyRaw (fun z : Plan => z.1) := fst
  have js := (i.comp fst).comp fst
  have j : PolyRaw (fun p : Plan × Job => p.2) := snd
  have positive := rawAll (p := fun _ t => decide (0 < t.1) && decide (0 < t.2.1) &&
    decide (0 < t.2.2)) js (boolOp Bool.and (boolOp Bool.and
      (((const 0).pair (j.comp fst)).comp natLt) (((const 0).pair (j.comp snd_fst)).comp natLt))
      (((const 0).pair (j.comp snd_snd)).comp natLt))
  have n := js.comp length
  have k := (i.comp fst).comp snd
  have goal := i.comp snd_snd
  have valid := rawAll (p := fun z t => decide (t < z.1.1.1.length)) (i.comp snd_fst)
    ((snd.pair (fst.comp n)).comp natLt)
  have cover := rawAll (p := fun z t => decide (t ∈ z.2)) (js.comp rangeLength)
    ((snd.pair (fst.comp snd)).comp rawMem)
  have wf := boolOp Bool.and (boolOp Bool.and (boolOp Bool.and positive
    (((const 0).pair k).comp natLt)) valid) (((const 0).pair goal).comp natLt)
  have perm := boolOp Bool.and (((snd.comp length).pair n).comp natEq) cover
  exact boolOp (fun a b => a && !b) (boolOp (fun a b => a && !b) (boolOp Bool.and wf perm)
    ((k.pair rawWeight).comp natLt)) ((rawCount.pair goal).comp natLt)

private theorem check_iff (i : Input) (o : List ℕ) : check (i, o) ↔
    WellFormed i ∧ o.Perm (List.range i.1.1.length) ∧ WeightedTardy i.1.1 o ≤ i.1.2 ∧
      i.2.2 ≤ onTimeInS i.1.1 i.2.1 o := by
  have perm (n : ℕ) : o.Perm (List.range n) ↔ o.length = n ∧ (∀ k < n, k ∈ o) := by
    constructor
    · intro hp
      exact ⟨by simpa using hp.length_eq, fun _ hk => hp.mem_iff.mpr (List.mem_range.mpr hk)⟩
    · rintro ⟨hl, hs⟩
      exact ((List.nodup_range.subperm (fun a ha => hs a (List.mem_range.mp ha))).perm_of_length_le
        (by simp [hl])).symm
  simp [check, WellFormed, perm, and_assoc]

-- A failed input decoding must be rejected. A failed witness decoding can be read as the
-- empty order: the verifier still checks coverage and both numerical constraints.
private def invalid : Input := (([], 0), [], 0)

private def verify (z : List Bool × List Bool) : Bool :=
  check ((bitDecode z.1).elim invalid id, (bitDecode z.2).elim [] id)

private theorem polyVerify : IsPolyTime verify := by
  have hc : PolyCanonical Input := polyCanonical_prod sourceCanonical
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat)
  have hd : PolyDecodable Input := polyDecodable_prod sourceDecodable
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)
  have i := of_bits (decodeElim hc hd PolyRaw.id invalid)
  have o := of_bits (decodeElim (polyCanonical_list polyCanonical_nat)
    (polyDecodable_list polyDecodable_nat) PolyRaw.id [])
  exact (((fst.comp i).pair (snd.comp o)).comp rawCheck).isPolyTime

private theorem membership : constrainedSequencingDec ∈ NP := by
  refine ⟨Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [constrainedSequencingDec, hx, verify, check_iff, invalid, WellFormed]
  | some i =>
    simp only [constrainedSequencingDec, hx, decide_eq_true_eq, verify, Option.elim_some, id_eq,
      check_iff, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_one]
    constructor
    · rintro ⟨hw, o, hp, hwt, hc⟩
      refine ⟨bitEncode o, ?_, by simpa [bitDecode_bitEncode] using And.intro hw ⟨hp, hwt, hc⟩⟩
      obtain ⟨a, b, rfl, ha, _⟩ := decoded_pair_parts hx
      have hn : i.1.1.length ≤ a.length := decoded_fst_list_length_le ha
      have hl : o.length = i.1.1.length := by simpa using hp.length_eq
      rw [List.length_append, length_delimit]
      have hb : i.1.1.length ≤ 2 * a.length + 1 + b.length := hn.trans (by omega)
      exact bounded_nat_list_encode_length_le o _ (hl.le.trans hb)
        (fun _ hj => (List.mem_range.mp (hp.mem_iff.mp hj)).trans_le hb)
    · rintro ⟨w, _, hw, hp, hwt, hc⟩
      exact ⟨hw, _, hp, hwt, hc⟩

/-! ### Reduction from weighted tardy jobs -/

-- With n jobs including the dummy, scaling by n + 1 reserves n units of slack.
private def pad (n : ℕ) (j : Job) : Job :=
  ((n + 1) * j.1 + 1, (n + 1) * j.2.1 + n, (n + 1) * j.2.2 + 1)

private def jobs (n : ℕ) (js : List Job) : List Job := (1, 1, 1) :: js.map (pad n)

private def transform (i : WeightedTardyJobsInstance) : Input :=
  let n := i.1.length + 1
  ((jobs n i.1, (n + 1) * i.2 + n), [0], 1)

private theorem rawTransform : PolyRaw transform := by
  have js : PolyRaw (fun i : WeightedTardyJobsInstance => i.1) := fst
  have n := (js.comp length).comp succ
  have m := n.comp succ
  have j : PolyRaw (fun p : WeightedTardyJobsInstance × Job => p.2) := snd
  have t := (fst (β := Job)).comp m
  have h := listMap (f := fun i : WeightedTardyJobsInstance => pad (i.1.length + 1)) js
    (((t.natMul (j.comp fst)).comp succ).pair
      (((t.natMul (j.comp snd_fst)).natAdd (fst.comp n)).pair
        ((t.natMul (j.comp snd_snd)).comp succ)))
  exact (((const (1, 1, 1)).cons h).pair ((m.natMul snd).natAdd n)).pair (const ([0], 1))

-- The new value y of either accumulator after k steps differs from the scaled old value x
-- by at most k. Thus a bound with n units of slack gives the same answer for k ≤ n.
private def Within (n k x y : ℕ) : Prop := (n + 1) * x ≤ y ∧ y ≤ (n + 1) * x + k

private theorem Within.compare {n k x y : ℕ} (h : Within n k x y) (hk : k ≤ n) (d : ℕ) :
    y ≤ (n + 1) * d + n ↔ x ≤ d := by
  unfold Within at h
  constructor
  · intro hy
    by_contra! hx
    have hm := Nat.mul_le_mul_left (n + 1) (show d + 1 ≤ x from hx)
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega
  · intro hx
    have := Nat.mul_le_mul_left (n + 1) hx
    omega

private theorem Within.add {n k x y : ℕ} (h : Within n k x y) (a : ℕ) :
    Within n (k + 1) (x + a) (y + ((n + 1) * a + 1)) := by
  unfold Within at *
  rw [Nat.mul_add]
  omega

private def original : ℕ → Option ℕ
  | 0 => none
  | k + 1 => some k

private theorem simulation (js : List Job) (n : ℕ) (o : List ℕ) (hl : o.length ≤ n)
    (ho : ∀ j ∈ o, j ≤ js.length) :
    let a := (o.filterMap original).foldl (WeightedTardyStep js) (0, 0)
    let b := o.foldl (WeightedTardyStep (jobs n js)) (0, 0)
    Within n o.length a.1 b.1 ∧ Within n o.length a.2 b.2 := by
  induction o using List.reverseRecOn with
  | nil => simp [Within]
  | append_singleton l j ih =>
    rw [List.length_append, List.length_singleton] at hl
    obtain ⟨ht, hw⟩ := ih (by omega) (fun k hk => ho k (by simp [hk]))
    have hj := ho j (by simp)
    simp only [List.filterMap_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.length_append, List.length_singleton]
    cases j with
    | zero =>
      have lookup : (jobs n js).getD 0 (0, 0, 0) = (1, 1, 1) := rfl
      simp only [List.filterMap_cons, original, List.filterMap_nil, List.foldl_nil,
        WeightedTardyStep, lookup]
      unfold Within at ht hw ⊢
      split <;> omega
    | succ j =>
      have hj' : j < js.length := hj
      have lookup : (jobs n js).getD (j + 1) (0, 0, 0) = pad n (js.getD j (0, 0, 0)) := by
        rw [jobs, List.getD_cons_succ, List.getD_eq_getElem _ _ (by simpa using hj'),
          List.getElem_map, List.getD_eq_getElem _ _ hj']
      simp only [List.filterMap_cons, original, List.filterMap_nil, List.foldl_cons,
        List.foldl_nil, WeightedTardyStep, lookup, pad]
      have ht' := ht.add (js.getD j (0, 0, 0)).1
      refine ⟨ht', ?_⟩
      have late := not_congr (ht'.compare hl (js.getD j (0, 0, 0)).2.1)
      rw [not_le, not_le] at late
      simp only [late]
      split
      · exact hw.add _
      · simp only [Nat.add_zero]
        unfold Within at hw ⊢
        omega

private theorem weight_iff (i : WeightedTardyJobsInstance) (o : List ℕ)
    (hp : o.Perm (List.range (i.1.length + 1))) :
    WeightedTardy (transform i).1.1 o ≤ (transform i).1.2 ↔
      WeightedTardy i.1 (o.filterMap original) ≤ i.2 := by
  have hl : o.length ≤ i.1.length + 1 := by simpa using hp.length_eq.le
  have ho : ∀ j ∈ o, j ≤ i.1.length := fun _ h => Nat.lt_succ_iff.mp
    (List.mem_range.mp (hp.mem_iff.mp h))
  exact (simulation i.1 _ o hl ho).2.compare hl i.2

private theorem transform_iff (i : WeightedTardyJobsInstance) :
    WellFormed (transform i) ∧ ConstrainedSequencingFeasible (transform i) ↔
      WeightedTardyJobsFeasible i := by
  have len : (transform i).1.1.length = i.1.length + 1 := by simp [transform, jobs]
  have unshift : original ∘ Nat.succ = some := rfl
  constructor
  · rintro ⟨_, o, hp, hw, _⟩
    rw [len] at hp
    refine ⟨o.filterMap original, ?_, (weight_iff i o hp).mp hw⟩
    have h := hp.filterMap original
    rw [List.range_succ_eq_map, List.filterMap_cons, original] at h
    simpa only [List.filterMap_map, unshift, List.filterMap_some] using h
  · rintro ⟨o, hp, hw⟩
    have h : (0 :: o.map Nat.succ).Perm (List.range (i.1.length + 1)) := by
      rw [List.range_succ_eq_map]
      exact (hp.map Nat.succ).cons 0
    refine ⟨?_, 0 :: o.map Nat.succ, len.symm ▸ h, (weight_iff i _ h).mpr ?_, ?_⟩
    · refine ⟨?_, by simp [transform], by simp [transform, jobs], Nat.zero_lt_one⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · decide
      · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hj
        simp [pad]
    · simpa only [List.filterMap_cons, original, List.filterMap_map, unshift,
        List.filterMap_some] using hw
    · rw [onTimeInS, List.foldl_cons]
      apply List.foldlRecOn (motive := fun s : ℕ × ℕ => 1 ≤ s.2)
      · simp [transform, jobs, onTimeStep]
      · intro s hs j _
        exact hs.trans (Nat.le_add_right _ _)

private theorem reduction : Cslib.CookLevin.PolyManyOneRed weightedTardyJobsDec
    constrainedSequencingDec := by
  have h := decodeElim sourceCanonical sourceDecodable rawTransform invalid
  refine ⟨_, h.comp polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := WeightedTardyJobsInstance) x with
  | none => simp [weightedTardyJobsDec, constrainedSequencingDec, hx, bitDecode_bitEncode,
      WellFormed, invalid]
  | some i => simp [weightedTardyJobsDec, constrainedSequencingDec, hx, bitDecode_bitEncode,
      transform_iff]

/-- **CONSTRAINED SEQUENCING TO MINIMIZE TARDY TASK WEIGHT is NP-complete.** Source: Crescenzi
and Kann, MAXIMUM CONSTRAINED SEQUENCING TO MINIMIZE TARDY TASK WEIGHT; Zuckerman (1996),
problem 19. The unconstrained problem is Garey and Johnson (1979), [SS3], and Karp (1972). -/
public theorem constrainedSequencing_npComplete :
    constrainedSequencingDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L constrainedSequencingDec :=
  ⟨membership, Cslib.Complexity.NPHard.of_polyManyOneRed weightedTardyJobs_npComplete.2 reduction⟩

end MetaMathlibExt.Complexity.NPComplete.ConstrainedSequencingToMinimizeTardyTaskWeight
