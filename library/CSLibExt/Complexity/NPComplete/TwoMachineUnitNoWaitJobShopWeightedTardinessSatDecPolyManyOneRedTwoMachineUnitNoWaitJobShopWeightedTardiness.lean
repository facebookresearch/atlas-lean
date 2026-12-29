/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedTardinessDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Data.List.SublistSum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to two-machine unit-time no-wait job shop with total weighted tardiness

The reduction sends a PARTITION instance to even-length jobs with a common due date and a
tardiness bound of zero. Jobs with the same start-time parity share a capacity bound. Conversely,
a balanced partition gives a feasible schedule by starting its two parts one time unit apart.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedTardiness

open Finset

private abbrev Instance := TwoMachineUnitNoWaitJobShopWeightedTardinessInstance
private abbrev JobIndex (i : Instance) := Fin i.1.length

private theorem operation_time {i : Instance} (σ : Operation i → ℕ)
    (hw : ∀ j (k k' : Fin (i.1.get j).2.1), k'.val = k.val + 1 →
      σ ⟨j, k'⟩ = σ ⟨j, k⟩ + 1)
    (j : JobIndex i) (hj : 0 < (i.1.get j).2.1) (k : Fin (i.1.get j).2.1) :
    σ ⟨j, k⟩ = σ ⟨j, ⟨0, hj⟩⟩ + k.val := by
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [hw j ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl, ih (by omega)]
    rfl

private theorem partition_of_feasible {i : Instance} {d : ℕ} {w : JobIndex i → ℕ}
    (jobs : ∀ j, i.1.get j = (1, 2 * w j, 2 * d + 1, 1))
    (pos : ∀ j, 0 < w j) (zero : i.2 = 0) (total : ∑ j, w j = 2 * d)
    (h : TwoMachineUnitNoWaitJobShopWeightedTardinessFeasible i) :
    ∃ S : Finset (JobIndex i), ∑ j ∈ S, w j = d := by
  obtain ⟨σ, sep, chain, C, last, cost⟩ := h
  have len (j : JobIndex i) : (i.1.get j).2.1 = 2 * w j := by rw [jobs]
  have positive (j : JobIndex i) : 0 < (i.1.get j).2.1 := by
    rw [len]
    exact Nat.mul_pos (by decide) (pos j)
  let start (j : JobIndex i) := σ ⟨j, ⟨0, positive j⟩⟩
  have deadline (j : JobIndex i) : start j + 2 * w j ≤ 2 * d + 1 := by
    let k : Fin (i.1.get j).2.1 := ⟨2 * w j - 1, by have := pos j; rw [len]; omega⟩
    have hc := last j k (by have := pos j; simp only [k, len]; omega)
    rw [operation_time σ chain j (positive j)] at hc
    have hcost := single_le_sum (f := fun j => (i.1.get j).2.2.2 * (C j - (i.1.get j).2.2.1))
      (fun _ _ => Nat.zero_le _) (mem_univ j)
    rw [jobs j] at hcost
    rw [zero] at cost
    dsimp only at hcost
    rw [one_mul] at hcost
    have tardiness := hcost.trans cost
    change C j = start j + (2 * w j - 1) + 1 at hc
    omega
  let slots (j : JobIndex i) := Ico (start j / 2) (start j / 2 + w j)
  have noOverlap (a b : JobIndex i) (hne : a ≠ b) (hp : start a % 2 = start b % 2) :
      Disjoint (slots a) (slots b) := by
    refine disjoint_left.mpr fun t ha hb => ?_
    obtain ⟨ha₁, ha₂⟩ := mem_Ico.mp ha
    obtain ⟨hb₁, hb₂⟩ := mem_Ico.mp hb
    let k : Fin (i.1.get a).2.1 := ⟨2 * (t - start a / 2), by rw [len]; omega⟩
    let l : Fin (i.1.get b).2.1 := ⟨2 * (t - start b / 2), by rw [len]; omega⟩
    have hmachine : machine i ⟨a, k⟩ = machine i ⟨b, l⟩ := by
      unfold machine
      dsimp only
      have first (j : JobIndex i) : (i.1.get j).1 = 1 := congrArg Prod.fst (jobs j)
      rw [first a, first b]
      simp [k, l]
    have hs := sep ⟨a, k⟩ ⟨b, l⟩ (fun he => hne (congrArg Sigma.fst he)) hmachine
    rw [operation_time σ chain a (positive a), operation_time σ chain b (positive b)] at hs
    change start a + 2 * (t - start a / 2) + 1 ≤ start b + 2 * (t - start b / 2) ∨
      start b + 2 * (t - start b / 2) + 1 ≤ start a + 2 * (t - start a / 2) at hs
    omega
  have capacity (S : Finset (JobIndex i))
      (parity : ∀ a ∈ S, ∀ b ∈ S, start a % 2 = start b % 2) : ∑ j ∈ S, w j ≤ d := by
    have apart : (S : Set (JobIndex i)).PairwiseDisjoint slots :=
      fun a ha b hb hne => noOverlap a b hne (parity a ha b hb)
    have inside : S.biUnion slots ⊆ range d := by
      intro t ht
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp ht
      have hlt : t < start j / 2 + w j := (mem_Ico.mp hj).2
      have := deadline j
      exact mem_range.mpr (by omega)
    calc
      ∑ j ∈ S, w j = (S.biUnion slots).card := by
        rw [card_biUnion apart]
        simp [slots, Nat.card_Ico]
      _ ≤ d := by simpa using card_le_card inside
  let S := univ.filter fun j => start j % 2 = 0
  have hS : ∑ j ∈ S, w j ≤ d :=
    capacity S fun a ha b hb => ((mem_filter.mp ha).2).trans ((mem_filter.mp hb).2).symm
  have hT : ∑ j ∈ Sᶜ, w j ≤ d := capacity Sᶜ fun a ha b hb => by
    have h₁ : start a % 2 ≠ 0 := by simpa [S] using ha
    have h₂ : start b % 2 ≠ 0 := by simpa [S] using hb
    omega
  have hsum := sum_add_sum_compl S w
  exact ⟨S, by omega⟩

private theorem feasible_of_partition {i : Instance} {d : ℕ} {w : JobIndex i → ℕ}
    (jobs : ∀ j, i.1.get j = (1, 2 * w j, 2 * d + 1, 1))
    (total : ∑ j, w j = 2 * d) (S : Finset (JobIndex i)) (hS : ∑ j ∈ S, w j = d) :
    TwoMachineUnitNoWaitJobShopWeightedTardinessFeasible i := by
  have hT : ∑ j ∈ Sᶜ, w j = d := by
    have := sum_add_sum_compl S w
    omega
  let lane (j : JobIndex i) : ℕ := if j ∈ S then 0 else 1
  let earlier (j : JobIndex i) := univ.filter fun k => k < j ∧ lane k = lane j
  let loadBefore (j : JobIndex i) := ∑ k ∈ earlier j, w k
  have through (j : JobIndex i) : loadBefore j + w j = ∑ k ∈ insert j (earlier j), w k := by
    rw [sum_insert (by simp [earlier])]
    exact add_comm _ _
  have finishes (j : JobIndex i) : loadBefore j + w j ≤ d := by
    rw [through]
    have subset (T : Finset (JobIndex i)) (h : ∀ k, lane k = lane j → k ∈ T) :
        insert j (earlier j) ⊆ T := by
      intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · exact h k rfl
      · exact h k (mem_filter.mp hk).2.2
    by_cases hj : j ∈ S
    · exact (sum_le_sum_of_subset (subset S (by simp [lane, hj]))).trans hS.le
    · exact (sum_le_sum_of_subset (subset Sᶜ (by simp [lane, hj]))).trans hT.le
  have precedes {a b : JobIndex i} (hab : a < b) (hl : lane a = lane b) :
      loadBefore a + w a ≤ loadBefore b := by
    rw [through]
    apply sum_le_sum_of_subset
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · exact mem_filter.mpr ⟨mem_univ _, hab, hl⟩
    · obtain ⟨_, hlt, hsame⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_univ _, hlt.trans hab, hsame.trans hl⟩
  let start (j : JobIndex i) := 2 * loadBefore j + lane j
  have small (j : JobIndex i) : lane j < 2 := by simp only [lane]; split <;> decide
  have len (j : JobIndex i) : (i.1.get j).2.1 = 2 * w j := by rw [jobs]
  refine ⟨fun o => start o.1 + o.2.val, ?_, ?_, fun j => start j + 2 * w j, ?_, ?_⟩
  · rintro ⟨a, k⟩ ⟨b, l⟩ hne hm
    change start a + k.val + 1 ≤ start b + l.val ∨ start b + l.val + 1 ≤ start a + k.val
    suffices h : start a + k.val ≠ start b + l.val by omega
    intro he
    have hp : k.val % 2 = l.val % 2 := by
      unfold machine at hm
      dsimp only at hm
      have first (j : JobIndex i) : (i.1.get j).1 = 1 := congrArg Prod.fst (jobs j)
      rw [first a, first b] at hm
      split_ifs at hm <;> omega
    have hl : lane a = lane b := by
      have := small a
      have := small b
      dsimp only [start] at he
      omega
    have earlierTime (j j' : JobIndex i) (q : Fin (i.1.get j).2.1)
        (r : Fin (i.1.get j').2.1) (hj : j < j') (hl : lane j = lane j') :
        start j + q.val < start j' + r.val := by
      have hbound : q.val < 2 * w j := q.isLt.trans_le (len j).le
      have := precedes hj hl
      dsimp only [start]
      omega
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact (earlierTime a b k l hab hl).ne he
    · exact hne (congrArg (fun z : Fin (i.1.get a).2.1 => (⟨a, z⟩ : Operation i))
        (Fin.ext (by omega)))
    · exact (earlierTime b a l k hba hl.symm).ne he.symm
  · intro j k l hl
    change start j + l.val = start j + k.val + 1
    omega
  · intro j k hk
    have hk' := hk.trans (len j)
    change start j + 2 * w j = start j + k.val + 1
    omega
  · have z (j : JobIndex i) :
        (i.1.get j).2.2.2 * (start j + 2 * w j - (i.1.get j).2.2.1) = 0 := by
      rw [jobs]
      have := finishes j
      have := small j
      simp only [one_mul, Nat.sub_eq_zero_iff_le, start]
      omega
    simp only [z, sum_const_zero, Nat.zero_le]

private def job (d a : ℕ) : ℕ × ℕ × ℕ × ℕ := (1, 2 * a, 2 * d + 1, 1)

private def instanceOf (d : ℕ) (xs : List ℕ) : Instance := (xs.map (job d), 0)

private theorem instanceOf_iff (d : ℕ) (xs : List ℕ) (ht : xs.sum = 2 * d)
    (hp : ∀ a ∈ xs, 0 < a) :
    (WellFormed (instanceOf d xs) ∧
      TwoMachineUnitNoWaitJobShopWeightedTardinessFeasible (instanceOf d xs)) ↔
    ∃ ys : List ℕ, ys.Sublist xs ∧ ys.sum = d := by
  let i := instanceOf d xs
  let w (j : JobIndex i) := (i.1.get j).2.1 / 2
  have jobs (j : JobIndex i) : i.1.get j = job d (w j) := by
    have hm := List.get_mem i.1 j
    change i.1.get j ∈ xs.map (job d) at hm
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hm
    change i.1.get j = job d ((i.1.get j).2.1 / 2)
    rw [← ha]
    simp [job]
  have hw : WellFormed i := by
    intro t hm
    change t ∈ xs.map (job d) at hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    have := hp a ha
    simp [job]
    omega
  have pos (j : JobIndex i) : 0 < w j := by
    have h := (hw _ (List.get_mem i.1 j)).2
    rw [jobs] at h
    change 0 < 2 * w j at h
    omega
  have hwmap : (List.finRange i.1.length).map w = xs := by
    change List.map ((fun a : ℕ × ℕ × ℕ × ℕ => a.2.1 / 2) ∘ i.1.get) _ = xs
    rw [← List.map_map, ← List.ofFn_eq_map, List.ofFn_get]
    simp [i, instanceOf, List.map_map, Function.comp_def, job]
  have total : ∑ j, w j = 2 * d := by
    rw [← Fin.sum_ofFn, List.ofFn_eq_map, hwmap, ht]
  have sub := List.exists_sublist_map_sum_eq_iff (List.finRange i.1.length)
    (List.nodup_finRange _) w d
  rw [hwmap] at sub
  change (WellFormed i ∧ TwoMachineUnitNoWaitJobShopWeightedTardinessFeasible i) ↔ _
  rw [sub]
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨S, hS⟩ := partition_of_feasible jobs pos rfl total h
    exact ⟨S, fun j _ => List.mem_finRange j, hS⟩
  · rintro ⟨S, _, hS⟩
    exact ⟨hw, feasible_of_partition jobs total S hS⟩

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyDecode polyEncode polyLengthLe polySize)
open Partition

private theorem encode_empty {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := by rw [bitEncode_eq_flatMap]; rfl

private theorem encode_odd (n : ℕ) : bitEncode (2 * n + 1) = true :: bitEncode n := by
  simp only [BinaryNatEncoding.bitEncode_nat]
  rw [TM2Recursive.encodeNat_eq_cons (by omega : 2 * n + 1 ≠ 0)]
  have hm : (2 * n + 1) % 2 = 1 := by omega
  have hd : (2 * n + 1) / 2 = n := by omega
  simp [hm, hd]

private def emitJob (due size : Bits) : Bits :=
  if size.isEmpty then [] else
    delimit (delimit [true] ++ delimit (false :: size) ++ delimit due ++ [true])

private theorem emitJob_encode (d a : ℕ) :
    emitJob (bitEncode (2 * d + 1)) (bitEncode a) =
      bitEncode (([a].filter (· != 0)).map (job d)) := by
  by_cases ha : a = 0
  · subst a
    rfl
  · have hn : (bitEncode a).isEmpty = false := by
      apply List.isEmpty_eq_false_iff.mpr
      intro he
      have h := bitDecode_bitEncode a
      rw [he] at h
      exact ha (Option.some.inj h).symm
    have hd : bitEncode (2 * a) = false :: bitEncode a := by
      simp only [BinaryNatEncoding.bitEncode_nat]
      rw [TM2Recursive.encodeNat_eq_cons (by omega : 2 * a ≠ 0)]
      have : 2 * a / 2 = a := by omega
      simp [this]
    have hs : [a].filter (· != 0) = [a] := by simp [ha]
    rw [hs, List.map_cons, List.map_nil, bitEncode_cons]
    have payload : bitEncode (job d a) =
        delimit (bitEncode (1 : ℕ)) ++ (delimit (bitEncode (2 * a)) ++
          (delimit (bitEncode (2 * d + 1)) ++ bitEncode (1 : ℕ))) := by
      unfold job
      rfl
    have one : bitEncode (1 : ℕ) = [true] := rfl
    unfold emitJob
    rw [hn]
    simp only [Bool.false_eq_true, ite_false, payload, encode_empty, List.append_nil, one, hd,
      List.append_assoc]

-- Framing the accumulated jobs lets us ignore the reserve after them. Rebuilding the state
-- recomputes the reserve from the remaining input, releasing space for the job just written.
private def state (todo due done : Bits) : Bits :=
  delimit todo ++ (delimit due ++ (delimit done ++
    List.replicate (8 * (todo.length + due.length + 8) ^ 2) false))

private def doneOf (s : Bits) : Bits := firstFrame (afterFrame (afterFrame s))

private def writeJob (s : Bits) : Bits :=
  let todo := firstFrame s
  let due := firstFrame (afterFrame s)
  state (afterFrame todo) due (doneOf s ++ emitJob due (firstFrame todo))

private def boundedStep (s : Bits) : Bits :=
  if decide ((writeJob s).length ≤ s.length) then writeJob s else s

private theorem writeJob_state (todo due done : Bits) :
    writeJob (state todo due done) =
      state (afterFrame todo) due (done ++ emitJob due (firstFrame todo)) := by
  simp [writeJob, doneOf, state]

private theorem jobFits (size todo due done : Bits) :
    (state todo due (done ++ emitJob due size)).length ≤
      (state (delimit size ++ todo) due done).length := by
  have cost : (emitJob due size).length ≤ 4 * size.length + 4 * due.length + 17 := by
    unfold emitJob
    split <;> simp only [List.length_nil, List.length_append, length_delimit, List.length_cons] <;>
      omega
  let m := todo.length + due.length
  let n := (delimit size ++ todo).length + due.length
  have hmn : m < n := by simp [m, n, length_delimit]
  have hs : (m + 8) ^ 2 ≤ (n + 7) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have gap : 8 * (m + 8) ^ 2 + 8 * (n + 8) ≤ 8 * (n + 8) ^ 2 := by
    nlinarith only [hs, Nat.zero_le n]
  dsimp only [m, n] at gap
  simp only [state, List.length_append, length_delimit, List.length_replicate] at gap ⊢
  omega

private theorem runJobs (d : ℕ) (xs : List ℕ) (done : Bits) (fuel : ℕ)
    (enough : xs.length ≤ fuel) :
    doneOf (boundedStep^[fuel] (state (bitEncode xs) (bitEncode (2 * d + 1)) done)) =
      done ++ bitEncode ((xs.filter (· != 0)).map (job d)) := by
  let due := bitEncode (2 * d + 1)
  induction xs generalizing done fuel with
  | nil =>
    have fixed : boundedStep (state [] due done) = state [] due done := by
      simp [boundedStep, writeJob_state, emitJob]
    rw [encode_empty]
    change doneOf (boundedStep^[fuel] (state [] due done)) = _
    rw [Function.iterate_fixed fixed]
    simp [doneOf, state, encode_empty]
  | cons a xs ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have step : boundedStep (state (bitEncode (a :: xs)) due done) =
          state (bitEncode xs) due (done ++ emitJob due (bitEncode a)) := by
        simp only [boundedStep, bitEncode_cons, writeJob_state, firstFrame_delimit,
          afterFrame_delimit, decide_eq_true_eq, ite_eq_left (jobFits _ _ _ _)]
      change doneOf (boundedStep^[fuel + 1] (state (bitEncode (a :: xs)) due done)) = _
      rw [Function.iterate_succ_apply, step, ih _ fuel (by simpa using enough)]
      simp only [due, emitJob_encode]
      by_cases ha : a = 0 <;> simp [ha, bitEncode_cons, encode_empty, List.append_assoc]

private def encodeSchedule (x : Bits) : Bits :=
  let s := state (afterFrame x) (true :: firstFrame x) []
  delimit (doneOf (boundedStep^[(bitEncode s).length + 1] s))

open Polynomial in
private theorem polyState {todo due done : Bits → Bits}
    (ht : IsPolyTime todo) (hd : IsPolyTime due) (hw : IsPolyTime done) :
    IsPolyTime (fun x => state (todo x) (due x) (done x)) := by
  have reserve := (polyAppend ht hd).comp (polySize (C 8 * (X + C 8) ^ 2))
  simpa only [state, Function.comp_apply, eval_mul, eval_pow, eval_add, eval_X, eval_C,
    List.length_append] using polyPack ht (polyPack hd (polyPack hw reserve))

private theorem polyEncodeSchedule : IsPolyTime encodeSchedule := by
  have self : IsPolyTime (id : Bits → Bits) := polyDecode polyEncode
  have due := polyAfterFrame.comp polyFirstFrame
  have size := polyFirstFrame.comp polyFirstFrame
  have done : IsPolyTime doneOf := polyAfterFrame.comp due
  have emits : IsPolyTime (fun s => emitJob (firstFrame (afterFrame s))
      (firstFrame (firstFrame s))) := by
    have fields := polyPack (polyConst [true]) (polyPack
      (polyAppend (polyConst [false]) size) (polyPack due (polyConst [true])))
    simpa only [emitJob, Function.comp_def, List.singleton_append, List.append_assoc] using
      polyIte (size.comp polyIsEmpty) (polyConst []) (fields.comp polyDelimit)
  have writes : IsPolyTime writeJob :=
    polyState (polyFirstFrame.comp polyAfterFrame) due (polyAppend done emits)
  have step : IsPolyTime boundedStep :=
    polyIte ((polyPair self writes).comp polyLengthLe) writes self
  have loop := step.iterate 0 fun s => by
    simp only [length_bitEncode_bits, Nat.add_zero, boundedStep, decide_eq_true_eq]
    split <;> omega
  have start := polyState polyAfterFrame (polyAppend (polyConst [true]) polyFirstFrame)
    (polyConst [])
  exact ((start.comp loop).comp done).comp polyDelimit

private theorem encodeSchedule_spec (d : ℕ) (xs : List ℕ) :
    encodeSchedule (encodeSS xs d) = bitEncode (instanceOf d (xs.filter (· != 0))) := by
  have hx : encodeSS xs d = delimit (bitEncode d) ++ bitEncode xs := by
    rw [bitEncode_eq_flatMap]
    rfl
  let s := state (bitEncode xs) (bitEncode (2 * d + 1)) []
  have items : xs.length ≤ (bitEncode xs).length := by
    rw [bitEncode_eq_flatMap]
    exact Cslib.Complexity.Karp.SSVerify.length_le_flatMap xs
  have fuel : xs.length ≤ (bitEncode s).length + 1 := by
    simp only [s, length_bitEncode_bits, state, List.length_append, length_delimit]
    omega
  simp only [encodeSchedule, hx, firstFrame_delimit, afterFrame_delimit, ← encode_odd]
  rw [runJobs d xs [] _ fuel, List.nil_append]
  change delimit _ = delimit _ ++ bitEncode (0 : ℕ)
  exact (List.append_nil _).symm

private def reduce (x : Bits) : Bits :=
  if (undelimitBlocks x).isSome then encodeSchedule (reduceToSubsetSum x) else []

private theorem reduce_correct (x : Bits) :
    partitionDec x = twoMachineUnitNoWaitJobShopWeightedTardinessDec (reduce x) := by
  classical
  have guard : (undelimitBlocks x).isSome = (bitDecode (α := List ℕ) x).isSome := by
    simp [Cslib.Complexity.PolynomialEncoding.decode_list_nat]
  rw [reduce, guard, partitionDec]
  cases hd : bitDecode (α := List ℕ) x with
  | none => rfl
  | some xs =>
    let ys := xs.map (· * 2)
    have total : (ys.filter (· != 0)).sum = 2 * xs.sum := by
      rw [List.sum_filter_bne_zero, mul_comm]
      simpa [ys] using List.sum_map_mul_right xs id 2
    have positive (a : ℕ) (ha : a ∈ ys.filter (· != 0)) : 0 < a := by
      have h : a ≠ 0 := by simpa using (List.mem_filter.mp ha).2
      omega
    rw [Bool.eq_iff_iff]
    simp only [Option.isSome_some, ite_true, reduceToSubsetSum, hd, encodeSchedule_spec,
      twoMachineUnitNoWaitJobShopWeightedTardinessDec, bitDecode_bitEncode, decide_eq_true_eq,
      feasible_iff_doubled_sublist]
    rw [instanceOf_iff xs.sum (ys.filter (· != 0)) total positive]
    change (∃ a : List ℕ, a.Sublist ys ∧ a.sum = xs.sum) ↔ _
    constructor
    · rintro ⟨a, ha, hsum⟩
      exact ⟨a.filter (· != 0), ha.filter _, (List.sum_filter_bne_zero a).trans hsum⟩
    · rintro ⟨a, ha, hsum⟩
      exact ⟨a, ha.trans List.filter_sublist, hsum⟩

/-- **SAT reduces to TWO-MACHINE UNIT-TIME NO-WAIT JOB SHOP, TOTAL WEIGHTED TARDINESS,.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Timkovsky (1998); Brucker and Knust, class table "Job-shop
problems with nowait". -/
public theorem satDec_polyManyOneRed_twoMachineUnitNoWaitJobShopWeightedTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoMachineUnitNoWaitJobShopWeightedTardinessDec
    := by
  apply (partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
  refine ⟨reduce, ?_, reduce_correct⟩
  exact polyIte polyUndelimitBlocksIsSome
    (MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyEncodeSchedule) (polyConst [])

end MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedTardiness
