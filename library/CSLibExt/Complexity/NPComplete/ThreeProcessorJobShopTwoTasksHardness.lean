/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), p. 242, problem [SS18] JOB-SHOP
SCHEDULING, comment: "NP-complete (in the ordinary sense) if ... `m = 3` and `n_j ≤ 2` for all
`j ∈ J`";
T. Gonzalez and S. Sahni, "Flowshop and jobshop schedules: complexity and approximation",
Operations Research 26 (1978), 36-52, doi:10.1287/opre.26.1.36.
-/
module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopTwoTasksDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.ThreeProcessorParallelTaskMakespanHardness
import CSLibExt.Computability.Complexity.Karp.FlowShop.Hardness
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to three-processor job-shop scheduling with at most two tasks per job

The reduction is polynomial-time on all bit strings, including malformed inputs.

The task indexing and schedule checks are adapted from
`CSLibExt.Complexity.NPComplete.JobShopScheduling.Hardness`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopTwoTasks

open JobShopScheduling BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding

private def shop (as : List ℕ) (b : ℕ) : JobShopSchedulingInstance :=
  (3, [(3 * b + 1, 1), (2 * b, 3)] :: [(2 * b, 3), (3 * b + 1, 2)] ::
    as.map (fun a => [(a, 1), (a, 2)]), 6 * b + 1)

private theorem wellFormed (as : List ℕ) (b : ℕ) : RestrictedWellFormed (shop as b) := by
  simp [RestrictedWellFormed, WellFormed, shop, List.isChain_cons_cons]
  grind

section Schedule

variable {as : List ℕ} {b : ℕ}

private abbrev JobIndex (as : List ℕ) (b : ℕ) := Fin (shop as b).2.1.length

private def front (as : List ℕ) (b : ℕ) : JobIndex as b := ⟨0, Nat.zero_lt_succ _⟩

private def back (as : List ℕ) (b : ℕ) : JobIndex as b := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩

private def row (b : ℕ) {j : ℕ} (hj : j < as.length) : JobIndex as b :=
  ⟨j + 2, by simpa [shop] using hj⟩

private theorem row_eq (b : ℕ) {j : ℕ} (hj : j < as.length) :
    (shop as b).2.1.get (row b hj) = [(as.getD j 0, 1), (as.getD j 0, 2)] := by
  simp only [shop, row, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_map,
    List.getD_eq_getElem _ _ hj]

private theorem job_cases (i : JobIndex as b) :
    i = front as b ∨ i = back as b ∨ ∃ j, ∃ hj : j < as.length, i = row b hj := by
  obtain ⟨_ | _ | j, h⟩ := i
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr ⟨j, by simpa [shop] using h, rfl⟩)

private theorem width (i : JobIndex as b) : ((shop as b).2.1.get i).length = 2 := by
  rcases job_cases i with rfl | rfl | ⟨j, hj, rfl⟩
  · rfl
  · rfl
  · rw [row_eq]; rfl

private def slot (i : JobIndex as b) (k : Fin 2) : Task (shop as b) :=
  ⟨i, ⟨k.val, by rw [width]; exact k.isLt⟩⟩

private theorem item_data {j : ℕ} (hj : j < as.length) (k : Fin 2) :
    taskProcessor (shop as b) (slot (row b hj) k) = k.val + 1 ∧
      taskLength (shop as b) (slot (row b hj) k) = as.getD j 0 := by
  simp only [taskLength, taskProcessor, slot, ← List.getD_eq_get _ (0, 0), row_eq]
  fin_cases k <;> exact ⟨rfl, rfl⟩

private theorem extract (hsum : as.sum = 2 * b) (h : JobShopSchedulingFeasible (shop as b)) :
    ∃ s : List ℕ, s.Sublist as ∧ s.sum = b := by
  obtain ⟨σ, hinj, hmach, hchain, hend⟩ := h
  have chain (i : JobIndex as b) :
      σ (slot i 0) + taskLength _ (slot i 0) ≤ σ (slot i 1) ∧
      σ (slot i 1) + taskLength _ (slot i 1) ≤ 6 * b + 1 :=
    ⟨hchain i (slot i 0).2 (slot i 1).2 rfl,
      hend i (slot i 1).2 (width i).symm⟩
  have sep (x y : Task (shop as b)) (hne : x.1.val ≠ y.1.val)
      (hp : taskProcessor _ x = taskProcessor _ y) :
      σ x + taskLength _ x ≤ σ y ∨ σ y + taskLength _ y ≤ σ x := by
    rcases lt_trichotomy (σ x) (σ y) with hlt | he | hgt
    · exact .inl (hmach y x hp.symm hlt)
    · exact (hne (congrArg (fun t : Task (shop as b) => t.1.val) (hinj x y hp he))).elim
    · exact .inr (hmach x y hp hgt)
  let u (k : Fin 2) (j : ℕ) := if hj : j < as.length then σ (slot (row b hj) k) else 0
  have hu (k : Fin 2) (j : ℕ) (hj : j < as.length) : u k j = σ (slot (row b hj) k) :=
    dite_eq_left hj
  have split (j : ℕ) (hj : j < as.length) :
      (u 0 j + as.getD j 0 ≤ b ∨ 5 * b + 1 ≤ u 1 j) ∧ u 1 j + as.getD j 0 ≤ 6 * b + 1 := by
    have hf : σ (slot (front as b) 0) + (3 * b + 1) ≤ σ (slot (front as b) 1) ∧
        σ (slot (front as b) 1) + 2 * b ≤ 6 * b + 1 := chain (front as b)
    have hb : σ (slot (back as b) 0) + 2 * b ≤ σ (slot (back as b) 1) ∧
        σ (slot (back as b) 1) + (3 * b + 1) ≤ 6 * b + 1 := chain (back as b)
    have h₀ := sep (slot (row b hj) 0) (slot (front as b) 0)
      (by change j + 2 ≠ 0; omega) (item_data hj 0).1
    have h₁ := sep (slot (row b hj) 1) (slot (back as b) 1)
      (by change j + 2 ≠ 1; omega) (item_data hj 1).1
    have hc := chain (row b hj)
    rw [hu _ _ hj, hu _ _ hj]
    rw [show taskLength _ (slot (front as b) 0) = 3 * b + 1 from rfl] at h₀
    rw [show taskLength _ (slot (back as b) 1) = 3 * b + 1 from rfl] at h₁
    simp only [(item_data (b := b) hj 0).2, (item_data (b := b) hj 1).2] at hc h₀ h₁
    omega
  let t (j : ℕ) := if u 0 j + as.getD j 0 ≤ b then u 0 j else u 1 j
  refine FlowShop.sublist_of_two_windows (r := 5 * b + 1) hsum t ?_ ?_ ?_
  · intro j hj
    have := split j hj
    unfold t
    split <;> omega
  · intro j hj
    have := split j hj
    unfold t
    split <;> omega
  · intro j hj m hm hjm
    have same (k : Fin 2) : u k j + as.getD j 0 ≤ u k m ∨ u k m + as.getD m 0 ≤ u k j := by
      rw [hu _ _ hj, hu _ _ hm, ← (item_data (b := b) hj k).2, ← (item_data (b := b) hm k).2]
      exact sep _ _ (by change j + 2 ≠ m + 2; omega)
        ((item_data hj k).1.trans (item_data hm k).1.symm)
    have h₀ := same 0
    have h₁ := same 1
    have hj' := split j hj
    have hm' := split m hm
    unfold t
    split_ifs <;> omega

private theorem task_cases (x : Task (shop as b)) :
    x = slot (front as b) 0 ∨ x = slot (front as b) 1 ∨
    x = slot (back as b) 0 ∨ x = slot (back as b) 1 ∨
    ∃ j, ∃ hj : j < as.length, ∃ k : Fin 2, x = slot (row b hj) k := by
  obtain ⟨i, k⟩ := x
  let l : Fin 2 := ⟨k.val, k.isLt.trans_eq (width i)⟩
  change slot i l = _ ∨ slot i l = _ ∨ slot i l = _ ∨ slot i l = _ ∨
    ∃ j, ∃ hj : j < as.length, ∃ m : Fin 2, slot i l = slot (row b hj) m
  generalize l = m
  rcases job_cases i with rfl | rfl | ⟨j, hj, rfl⟩
  · fin_cases m <;> simp
  · fin_cases m <;> simp
  · exact .inr (.inr (.inr (.inr ⟨j, hj, m, rfl⟩)))

private def Ordered (σ : Task (shop as b) → ℕ) (x y : Task (shop as b)) : Prop :=
  σ x < σ y ∧ σ x + taskLength _ x ≤ σ y

private theorem feasible_of_slots (σ : Task (shop as b) → ℕ)
    (hs : ∀ x y, taskProcessor _ x = taskProcessor _ y →
      x = y ∨ Ordered σ x y ∨ Ordered σ y x)
    (hc : ∀ i : JobIndex as b, σ (slot i 0) + taskLength _ (slot i 0) ≤ σ (slot i 1) ∧
      σ (slot i 1) + taskLength _ (slot i 1) ≤ 6 * b + 1) :
    JobShopSchedulingFeasible (shop as b) := by
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · intro x y he hxy
    rcases hs x y he with h | h | h
    · exact h
    · exact (h.1.ne hxy).elim
    · exact (h.1.ne hxy.symm).elim
  · intro x y he hxy
    rcases hs x y he with rfl | h | h
    · exact (lt_irrefl _ hxy).elim
    · exact (h.1.not_ge hxy.le).elim
    · exact h.2
  · intro i k l hk
    have := l.isLt.trans_eq (width i)
    have hk₀ : k = (slot i 0).2 := Fin.ext (by change k.val = 0; omega)
    have hl₁ : l = (slot i 1).2 := Fin.ext (by change l.val = 1; omega)
    subst k l
    exact (hc i).1
  · intro i k hk
    have := width i
    have hk₁ : k = (slot i 1).2 := Fin.ext (by change k.val = 1; omega)
    subst k
    exact (hc i).2

private theorem schedule (hsum : as.sum = 2 * b) (hpos : ∀ a ∈ as, 0 < a)
    (h : ∃ s : List ℕ, s.Sublist as ∧ s.sum = b) : JobShopSchedulingFeasible (shop as b) := by
  obtain ⟨s, hs, hb⟩ := h
  obtain ⟨t, _, hw, hp⟩ := FlowShop.placeSublist hs (l := 0) (b := b) (r := 4 * b + 1)
    (d := 5 * b + 1) (by omega) (by omega) (by omega)
  let σ (x : Task (shop as b)) := match x.1.val with
    | 0 => if x.2.val = 0 then b else 4 * b + 1
    | 1 => if x.2.val = 0 then 0 else 2 * b
    | j + 2 => t.getD j 0 + if x.2.val = 0 then 0 else b
  have start (j : ℕ) (hj : j < as.length) (k : Fin 2) :
      σ (slot (row b hj) k) = t.getD j 0 + if k.val = 0 then 0 else b := rfl
  have len (j : ℕ) (hj : j < as.length) (k : Fin 2) := (item_data (b := b) hj k).2
  have pos (j : ℕ) (hj : j < as.length) : 0 < as.getD j 0 := by
    rw [List.getD_eq_getElem _ _ hj]
    exact hpos _ (List.getElem_mem hj)
  have early (j : ℕ) (hj : j < as.length) :
      Ordered σ (slot (front as b) 0) (slot (row b hj) 0) ∨
      Ordered σ (slot (row b hj) 0) (slot (front as b) 0) := by
    simp only [Ordered, start, len]
    change (b < t.getD j 0 ∧ b + (3 * b + 1) ≤ t.getD j 0) ∨
      (t.getD j 0 < b ∧ t.getD j 0 + as.getD j 0 ≤ b)
    have := pos j hj
    rcases hw j hj with h | h <;> omega
  have late (j : ℕ) (hj : j < as.length) :
      Ordered σ (slot (back as b) 1) (slot (row b hj) 1) ∨
      Ordered σ (slot (row b hj) 1) (slot (back as b) 1) := by
    simp only [Ordered, start, len]
    change (2 * b < t.getD j 0 + b ∧ 2 * b + (3 * b + 1) ≤ t.getD j 0 + b) ∨
      (t.getD j 0 + b < 2 * b ∧ t.getD j 0 + b + as.getD j 0 ≤ 2 * b)
    have := pos j hj
    rcases hw j hj with h | h <;> omega
  refine feasible_of_slots σ ?_ ?_
  · have p₀ : taskProcessor _ (slot (front as b) 0) = 1 := rfl
    have p₁ : taskProcessor _ (slot (front as b) 1) = 3 := rfl
    have q₀ : taskProcessor _ (slot (back as b) 0) = 3 := rfl
    have q₁ : taskProcessor _ (slot (back as b) 1) = 2 := rfl
    have pi (j : ℕ) (hj : j < as.length) (k : Fin 2) := (item_data (b := b) hj k).1
    have h₃ : Ordered σ (slot (back as b) 0) (slot (front as b) 1) := by
      change 0 < 4 * b + 1 ∧ 0 + 2 * b ≤ 4 * b + 1
      omega
    intro x y he
    rcases task_cases x with rfl | rfl | rfl | rfl | ⟨j, hj, k, rfl⟩ <;>
      rcases task_cases y with rfl | rfl | rfl | rfl | ⟨m, hm, l, rfl⟩ <;>
      simp only [p₀, p₁, q₀, q₁, pi] at he
    all_goals try exact .inl rfl
    all_goals try omega
    · have : l = 0 := Fin.ext (by omega)
      subst l
      exact .inr (early m hm)
    · exact .inr (.inr h₃)
    · exact .inr (.inl h₃)
    · have : l = 1 := Fin.ext (by omega)
      subst l
      exact .inr (late m hm)
    · have : k = 0 := Fin.ext (by omega)
      subst k
      exact .inr (early j hj).symm
    · have : k = 1 := Fin.ext (by omega)
      subst k
      exact .inr (late j hj).symm
    · have : k = l := Fin.ext (by omega)
      subst l
      by_cases hjm : j = m
      · subst m
        exact .inl rfl
      right
      simp only [Ordered, start, len]
      have := pos j hj
      have := pos m hm
      rcases lt_or_gt_of_ne hjm with h | h
      · rcases hp j hj m hm h with h' | h' <;> omega
      · rcases hp m hm j hj h with h' | h' <;> omega
  · intro i
    rcases job_cases i with rfl | rfl | ⟨j, hj, rfl⟩
    · change b + (3 * b + 1) ≤ 4 * b + 1 ∧ 4 * b + 1 + 2 * b ≤ 6 * b + 1
      omega
    · change 0 + 2 * b ≤ 2 * b ∧ 2 * b + (3 * b + 1) ≤ 6 * b + 1
      omega
    · simp only [start, len]
      change t.getD j 0 + as.getD j 0 ≤ t.getD j 0 + b ∧
        t.getD j 0 + b + as.getD j 0 ≤ 6 * b + 1
      rcases hw j hj with h | h <;> omega

end Schedule

private def instanceOf (as : List ℕ) : JobShopSchedulingInstance :=
  shop ((as.map (· * 2)).filter (· != 0)) as.sum

private theorem feasible_iff (as : List ℕ) :
    JobShopSchedulingFeasible (instanceOf as) ↔ Partition.PartitionFeasible as := by
  have hsum : ((as.map (· * 2)).filter (· != 0)).sum = 2 * as.sum := by
    rw [List.sum_filter_bne_zero]
    simpa [Nat.mul_comm] using List.sum_map_mul_right as id 2
  rw [← ThreeProcessorParallelTaskMakespan.two_bins]
  refine ⟨extract hsum, schedule hsum ?_⟩
  intro a ha
  exact Nat.pos_of_ne_zero (bne_iff_ne.mp (List.mem_filter.mp ha).2)

open Cslib.Complexity.PolynomialEncoding.FrameLoop

private theorem polyInstance : PolyRaw instanceOf := by
  have total : PolyRaw (fun as : List ℕ => as.sum) := by
    refine ⟨_, Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame,
      fun as => ?_⟩
    simp only [Function.comp_apply, Partition.reduceToSubsetSum, bitDecode_bitEncode,
      Cslib.Complexity.Karp.encodeSS, firstFrame_delimit, PolyRaw.encode_nat]
  have doubled : PolyRaw (fun as : List ℕ => as.map (· * 2)) :=
    PolyRaw.listMap (f := fun _ a => a * 2) PolyRaw.id
      (PolyRaw.snd.natMul (PolyRaw.const 2))
  have nonzero : PolyRaw (fun as : List ℕ => (as.map (· * 2)).filter (· != 0)) := by
    refine (PolyRaw.listFlatMap (f := fun _ a => if decide (a = 0) then [] else [a])
      doubled (PolyRaw.ite ((PolyRaw.snd.pair (PolyRaw.const 0)).comp PolyRaw.natEq)
        PolyRaw.nil PolyRaw.snd.singleton)).congr fun as => ?_
    induction as.map (· * 2) with
    | nil => rfl
    | cons a as ih =>
      rw [List.flatMap_cons, ih]
      by_cases ha : a = 0 <;> simp [ha]
  have rows : PolyRaw (fun as : List ℕ =>
      ((as.map (· * 2)).filter (· != 0)).map (fun a => [(a, 1), (a, 2)])) :=
    PolyRaw.listMap (f := fun _ a => [(a, 1), (a, 2)]) nonzero
      ((PolyRaw.snd.pair (PolyRaw.const 1)).cons (PolyRaw.snd.pair (PolyRaw.const 2)).singleton)
  have long := ((PolyRaw.const 3).natMul total).comp PolyRaw.succ
  have short := (PolyRaw.const 2).natMul total
  have first := (long.pair (PolyRaw.const 1)).cons (short.pair (PolyRaw.const 3)).singleton
  have second := (short.pair (PolyRaw.const 3)).cons (long.pair (PolyRaw.const 2)).singleton
  exact (PolyRaw.const 3).pair ((first.cons (second.cons rows)).pair
    (((PolyRaw.const 6).natMul total).comp PolyRaw.succ))

private def reducePartition (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := List ℕ) x).elim (0, [], 0) instanceOf)

private theorem polyReduce : IsPolyTime reducePartition :=
  (PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat)
    (polyDecodable_list polyDecodable_nat) polyInstance (0, [], 0)).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem reduce_correct (x : List Bool) :
    Partition.partitionDec x = threeProcessorJobShopTwoTasksDec (reducePartition x) := by
  rw [Bool.eq_iff_iff]
  cases hd : bitDecode (α := List ℕ) x with
  | none => simp [Partition.partitionDec, threeProcessorJobShopTwoTasksDec, reducePartition,
      hd, RestrictedWellFormed]
  | some as =>
    have hw : RestrictedWellFormed (instanceOf as) := wellFormed _ _
    simp [Partition.partitionDec, threeProcessorJobShopTwoTasksDec, reducePartition, hd,
      hw, feasible_iff]

/-- **SAT reduces to JOB-SHOP SCHEDULING with `m = 3` processors and at most two tasks per job.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS18], comment; Gonzalez and
Sahni (1978). -/
public theorem satDec_polyManyOneRed_threeProcessorJobShopTwoTasks :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeProcessorJobShopTwoTasksDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨reducePartition, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopTwoTasks
