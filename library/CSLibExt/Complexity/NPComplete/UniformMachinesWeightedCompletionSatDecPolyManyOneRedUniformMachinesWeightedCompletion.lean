/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UniformMachinesWeightedCompletionDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to uniform-machine weighted completion scheduling

The theorem
`satDec_polyManyOneRed_uniformMachinesWeightedCompletion`
reduces SAT to weighted completion scheduling for every fixed machine count at least two.
The construction uses PARTITION, two unit-speed machines, and sufficiently slow extra machines.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UniformMachinesWeightedCompletion

open Finset BitstringEncoding ComplexityTheory Computability
open UniformMachinesReleaseMakespan (completion IsNonOverlapping)
open MultiprocessorScheduling (Task taskLength)
open MultiprocessorSchedulingSpeedFactors (speed toMultiprocessorScheduling)

private theorem machine_lower {n : ℕ} (p S : Fin n → ℚ) (A : Finset (Fin n))
    (hp : ∀ t, 0 < p t) (hS : ∀ t, 0 ≤ S t)
    (hdis : ∀ t ∈ A, ∀ u ∈ A, t ≠ u → S t + p t ≤ S u ∨ S u + p u ≤ S t) :
    (∑ t ∈ A, p t) ^ 2 + ∑ t ∈ A, p t ^ 2 ≤
      2 * ∑ t ∈ A, p t * (S t + p t) ∧
    ∀ z, (∀ t ∈ A, S t + p t ≤ z) → ∑ t ∈ A, p t ≤ z ∨ A = ∅ := by
  induction A using Finset.induction_on_max_value S with
  | empty => simp
  | insert t A ht hmax ih =>
    have hA := ih (fun a ha b hb hne =>
      hdis a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hne)
    have hend (a) (ha : a ∈ A) : S a + p a ≤ S t := by
      rcases hdis a (mem_insert_of_mem ha) t (mem_insert_self _ _)
        (ne_of_mem_of_not_mem ha ht) with h | h
      · exact h
      · have := hmax a ha
        have := hp t
        linarith
    have hload : ∑ a ∈ A, p a ≤ S t := by
      rcases hA.2 _ hend with h | rfl
      · exact h
      · simpa using hS t
    constructor
    · simp only [sum_insert ht]
      nlinarith [hA.1, mul_nonneg (le_of_lt (hp t)) (sub_nonneg.mpr hload)]
    · intro z hz
      left
      rw [sum_insert ht]
      have := hz t (mem_insert_self _ _)
      linarith

private theorem machine_schedule {n : ℕ} (p : Fin n → ℚ) (A : Finset (Fin n))
    (hp : ∀ t, 0 ≤ p t) :
    ∃ S : Fin n → ℚ, (∀ t, 0 ≤ S t) ∧
      (∀ t ∈ A, S t + p t ≤ ∑ u ∈ A, p u) ∧
      (∀ t ∈ A, ∀ u ∈ A, t ≠ u → S t + p t ≤ S u ∨ S u + p u ≤ S t) ∧
      2 * (∑ t ∈ A, p t * (S t + p t)) =
        (∑ t ∈ A, p t) ^ 2 + ∑ t ∈ A, p t ^ 2 := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert t A ht ih =>
    obtain ⟨S, hS, hend, hdis, he⟩ := ih
    let T := Function.update S t (∑ u ∈ A, p u)
    have hold (u) (hu : u ∈ A) : T u = S u :=
      Function.update_of_ne (ne_of_mem_of_not_mem hu ht) _ _
    have hnew : T t = ∑ u ∈ A, p u := Function.update_self ..
    refine ⟨T, ?_, ?_, ?_, ?_⟩
    · intro u
      by_cases h : u = t
      · subst u; rw [hnew]; exact sum_nonneg fun _ _ => hp _
      · dsimp [T]; rw [Function.update_of_ne h]; exact hS _
    · intro u hu
      rw [sum_insert ht]
      rcases mem_insert.mp hu with rfl | hu
      · rw [hnew]; linarith
      · rw [hold u hu]; linarith [hend u hu, hp t]
    · intro u hu v hv hne
      rcases mem_insert.mp hu with rfl | hut
      · right
        have hv := (mem_insert.mp hv).resolve_left (Ne.symm hne)
        rw [hnew, hold v hv]
        exact hend v hv
      · rcases mem_insert.mp hv with rfl | hvt
        · left; rw [hold u hut, hnew]; exact hend u hut
        · rw [hold u hut, hold v hvt]; exact hdis u hut v hvt hne
    · have hs : (∑ u ∈ A, p u * (T u + p u)) =
          ∑ u ∈ A, p u * (S u + p u) :=
        sum_congr rfl fun u hu => by rw [hold u hu]
      rw [sum_insert ht, sum_insert ht, sum_insert ht, hs, hnew]
      nlinarith

private theorem two_machines_iff {n : ℕ} (p : Fin n → ℚ) (hp : ∀ t, 0 < p t) :
    (∃ c : Fin n → Bool, ∃ S : Fin n → ℚ, (∀ t, 0 ≤ S t) ∧
      (∀ t u, t ≠ u → c t = c u → S t + p t ≤ S u ∨ S u + p u ≤ S t) ∧
      4 * (∑ t, p t * (S t + p t)) ≤ (∑ t, p t) ^ 2 + 2 * ∑ t, p t ^ 2) ↔
    ∃ c : Fin n → Bool, 2 * (∑ t, if c t then p t else 0) = ∑ t, p t := by
  classical
  have split_sum (c : Fin n → Bool) (f : Fin n → ℚ) :
      (∑ t ∈ univ.filter (fun t => c t = true), f t) +
        (∑ t ∈ univ.filter (fun t => c t ≠ true), f t) = ∑ t, f t := by
    rw [sum_filter_add_sum_filter_not]
  constructor
  · rintro ⟨c, S, hS, hd, hc⟩
    let A := univ.filter fun t => c t = true
    let B := univ.filter fun t => c t ≠ true
    have hA := (machine_lower p S A hp hS (by
      intro t ht u hu hne
      exact hd t u hne ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm))).1
    have hB := (machine_lower p S B hp hS (by
      intro t ht u hu hne
      apply hd t u hne
      simp [(mem_filter.mp ht).2, (mem_filter.mp hu).2])).1
    have hs := split_sum c p
    have hq := split_sum c (fun t => p t ^ 2)
    have hw := split_sum c (fun t => p t * (S t + p t))
    change (∑ t ∈ A, p t) + (∑ t ∈ B, p t) = _ at hs
    change (∑ t ∈ A, p t ^ 2) + (∑ t ∈ B, p t ^ 2) = _ at hq
    change (∑ t ∈ A, p t * (S t + p t)) +
      (∑ t ∈ B, p t * (S t + p t)) = _ at hw
    have he : (∑ t ∈ A, p t) = ∑ t ∈ B, p t := by
      rw [← hs, ← hq, ← hw] at hc
      nlinarith only [hc, hA, hB,
        sq_nonneg ((∑ t ∈ A, p t) - ∑ t ∈ B, p t)]
    refine ⟨c, ?_⟩
    have ha : (∑ t ∈ A, p t) = ∑ t, if c t then p t else 0 := by
      simp [A, sum_filter]
    linarith
  · rintro ⟨c, hc⟩
    let A := univ.filter fun t => c t = true
    let B := univ.filter fun t => c t ≠ true
    obtain ⟨U, hU, -, hdU, heU⟩ := machine_schedule p A (fun t => (hp t).le)
    obtain ⟨V, hV, -, hdV, heV⟩ := machine_schedule p B (fun t => (hp t).le)
    let S := fun t => if c t then U t else V t
    have hcA (t) (ht : t ∈ A) : S t = U t := by simp [S, (mem_filter.mp ht).2]
    have hcB (t) (ht : t ∈ B) : S t = V t := by simp [S, (mem_filter.mp ht).2]
    refine ⟨c, S, ?_, ?_, ?_⟩
    · intro t
      dsimp only [S]
      split
      · exact hU t
      · exact hV t
    · intro t u hne he
      by_cases h : c t = true
      · have hu : c u = true := he ▸ h
        have htA : t ∈ A := mem_filter.mpr ⟨mem_univ _, h⟩
        have huA : u ∈ A := mem_filter.mpr ⟨mem_univ _, hu⟩
        rw [hcA t htA, hcA u huA]
        exact hdU t htA u huA hne
      · have hu : c u ≠ true := he ▸ h
        have htB : t ∈ B := mem_filter.mpr ⟨mem_univ _, h⟩
        have huB : u ∈ B := mem_filter.mpr ⟨mem_univ _, hu⟩
        rw [hcB t htB, hcB u huB]
        exact hdV t htB u huB hne
    · have hs := split_sum c p
      have hq := split_sum c (fun t => p t ^ 2)
      have hw := split_sum c (fun t => p t * (S t + p t))
      change (∑ t ∈ A, p t) + (∑ t ∈ B, p t) = _ at hs
      change (∑ t ∈ A, p t ^ 2) + (∑ t ∈ B, p t ^ 2) = _ at hq
      change (∑ t ∈ A, p t * (S t + p t)) +
        (∑ t ∈ B, p t * (S t + p t)) = _ at hw
      have eA : (∑ t ∈ A, p t * (S t + p t)) =
          ∑ t ∈ A, p t * (U t + p t) :=
        sum_congr rfl fun t ht => by rw [hcA t ht]
      have eB : (∑ t ∈ B, p t * (S t + p t)) =
          ∑ t ∈ B, p t * (V t + p t) :=
        sum_congr rfl fun t ht => by rw [hcB t ht]
      rw [eA, eB] at hw
      have ha : (∑ t ∈ A, p t) = ∑ t, if c t then p t else 0 := by
        simp [A, sum_filter]
      have hab : (∑ t ∈ A, p t) = ∑ t ∈ B, p t := by linarith
      rw [← hs, ← hq, ← hw]
      rw [hab] at heU ⊢
      linarith

private theorem selected_sum (xs : List ℕ) (k : ℕ) :
    (∃ c : Fin xs.length → Bool, (∑ t, if c t then xs[t.val] else 0) = k) ↔
      ∃ ys : List ℕ, ys.Sublist xs ∧ ys.sum = k := by
  induction xs generalizing k with
  | nil => simp
  | cons a xs ih =>
    constructor
    · rintro ⟨c, hc⟩
      change (∑ t : Fin (xs.length + 1), if c t then (a :: xs)[t] else 0) = k at hc
      rw [Fin.sum_univ_succ] at hc
      have hh := (ih (∑ t : Fin xs.length, if c t.succ then xs[t.val] else 0)).mp
        ⟨fun t => c t.succ, rfl⟩
      obtain ⟨ys, hy, he⟩ := hh
      cases h : c 0
      · exact ⟨ys, hy.cons a, by simpa [h, he] using hc⟩
      · exact ⟨a :: ys, hy.cons_cons a, by simpa [h, he] using hc⟩
    · rintro ⟨ys, hy, rfl⟩
      rcases List.sublist_cons_iff.mp hy with hy | ⟨zs, rfl, hz⟩
      · obtain ⟨c, hc⟩ := (ih ys.sum).mpr ⟨ys, hy, rfl⟩
        exact ⟨Fin.cons false c, by simpa [Fin.sum_univ_succ] using hc⟩
      · obtain ⟨c, hc⟩ := (ih zs.sum).mpr ⟨zs, hz, rfl⟩
        exact ⟨Fin.cons true c, by simpa [Fin.sum_univ_succ] using congrArg (a + ·) hc⟩

private theorem remove_zero_sum (xs : List ℕ) :
    (xs.filter (· != 0)).sum = xs.sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => by_cases h : a = 0 <;> simp [h, ih]

private theorem remove_zero_partition (xs : List ℕ) :
    Partition.PartitionFeasible (xs.filter (· != 0)) ↔ Partition.PartitionFeasible xs := by
  unfold Partition.PartitionFeasible
  rw [remove_zero_sum]
  constructor
  · rintro ⟨ys, hy, he⟩
    exact ⟨ys, hy.trans List.filter_sublist, he⟩
  · rintro ⟨ys, hy, he⟩
    exact ⟨ys.filter (· != 0), hy.filter _, by simpa [remove_zero_sum] using he⟩

private def bound (xs : List ℕ) : ℕ :=
  if xs.sum = 0 then 1 else xs.sum ^ 2 + 2 * (xs.map (· ^ 2)).sum

private def gadget (m : ℕ) (xs : List ℕ) : UniformMachinesWeightedCompletionInstance :=
  ((xs.map (2 * ·), (1, 1) :: (1, 1) :: List.replicate (m - 2) (1, bound xs + 1),
    bound xs), xs.map (2 * ·))

private theorem gadget_wellFormed (m : ℕ) (hm : 2 ≤ m) (xs : List ℕ)
    (hx : ∀ a ∈ xs, 0 < a) : WellFormed m (gadget m xs) := by
  have hp : ∀ p ∈ xs.map (2 * ·), 0 < p := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    exact Nat.mul_pos (by decide) (hx a ha)
  refine ⟨⟨hp, ?_, ?_, rfl⟩, hp, ?_⟩
  · simp [gadget]; omega
  · simp [gadget]
  · dsimp [gadget, bound]
    split
    · decide
    · positivity

private theorem gadget_speed (m : ℕ) (xs : List ℕ)
    (k : Fin (gadget m xs).1.2.1.length) :
    speed (gadget m xs).1 k = if k.val < 2 then 1 else 1 / (bound xs + 1 : ℚ) := by
  rcases k with ⟨k, hk⟩
  cases k with
  | zero => simp [speed, gadget]
  | succ k => cases k with
    | zero => simp [speed, gadget]
    | succ k => simp [speed, gadget, List.get_eq_getElem]

private theorem gadget_length (m : ℕ) (xs : List ℕ)
    (t : Task (toMultiprocessorScheduling (gadget m xs).1)) :
    taskLength (toMultiprocessorScheduling (gadget m xs).1) t =
      2 * xs[t.val]'(by
        simpa [MultiprocessorScheduling.Task, toMultiprocessorScheduling, gadget]
          using t.isLt) := by
  change (xs.map (2 * ·))[t.val] = _
  simp only [List.getElem_map]

private theorem gadget_weight (m : ℕ) (xs : List ℕ)
    (t : Task (toMultiprocessorScheduling (gadget m xs).1)) :
    weight (gadget m xs) t = 2 * xs[t.val]'(by
        simpa [MultiprocessorScheduling.Task, toMultiprocessorScheduling, gadget]
          using t.isLt) := by
  have ht : t.val < xs.length := by
    simpa [MultiprocessorScheduling.Task, toMultiprocessorScheduling, gadget] using t.isLt
  simp [weight, gadget, List.getD, ht]

-- Keeping the cardinalities as arguments lets us transport them before unfolding job indices.
private def scheduleBound (n q : ℕ) (p v : ℕ → ℚ) (K : ℚ) : Prop :=
  ∃ μ : Fin n → Fin q, ∃ S : Fin n → ℚ,
    (∀ t u, t ≠ u → μ t = μ u →
      S t + p t.val / v (μ t).val ≤ S u ∨ S u + p u.val / v (μ u).val ≤ S t) ∧
    (∀ t, 0 ≤ S t) ∧ ∑ t, p t.val * (S t + p t.val / v (μ t).val) ≤ K

private theorem gadget_feasible_form (m : ℕ) (xs : List ℕ) :
    UniformMachinesWeightedCompletionFeasible (gadget m xs) ↔
      ∃ μ : Fin xs.length → Fin (m - 2 + 1 + 1), ∃ S : Fin xs.length → ℚ,
        (∀ t u, t ≠ u → μ t = μ u →
          S t + (2 * (xs[t.val] : ℕ) : ℚ) / (if (μ t).val < 2 then 1 else
            1 / (bound xs + 1 : ℚ)) ≤ S u ∨
          S u + (2 * (xs[u.val] : ℕ) : ℚ) / (if (μ u).val < 2 then 1 else
            1 / (bound xs + 1 : ℚ)) ≤ S t) ∧
        (∀ t, 0 ≤ S t) ∧
        ∑ t, (2 * (xs[t.val] : ℕ) : ℚ) * (S t + (2 * (xs[t.val] : ℕ) : ℚ) /
          (if (μ t).val < 2 then 1 else 1 / (bound xs + 1 : ℚ))) ≤ bound xs := by
  let p : ℕ → ℚ := fun k => 2 * (xs.getD k 0 : ℚ)
  let v : ℕ → ℚ := fun k => if k < 2 then 1 else 1 / (bound xs + 1 : ℚ)
  have hp (t : Task (toMultiprocessorScheduling (gadget m xs).1)) :
      p t.val = 2 * (xs[t.val]'(by
        simpa [MultiprocessorScheduling.Task, toMultiprocessorScheduling, gadget]
          using t.isLt) : ℚ) := by
    have ht : t.val < xs.length := by
      simpa [MultiprocessorScheduling.Task, toMultiprocessorScheduling, gadget] using t.isLt
    simp [p, List.getD, ht]
  have h : UniformMachinesWeightedCompletionFeasible (gadget m xs) ↔
      scheduleBound (toMultiprocessorScheduling (gadget m xs).1).1.length
        (gadget m xs).1.2.1.length p v (bound xs) := by
    simp only [UniformMachinesWeightedCompletionFeasible, scheduleBound, IsNonOverlapping,
      completion, gadget_weight, gadget_length, gadget_speed, hp, v, Nat.cast_mul,
      Nat.cast_ofNat]
    rfl
  have hn : (toMultiprocessorScheduling (gadget m xs).1).1.length = xs.length := by
    simp [toMultiprocessorScheduling, gadget]
  have hq : (gadget m xs).1.2.1.length = m - 2 + 1 + 1 := by simp [gadget]
  rw [hn, hq] at h
  refine h.trans ?_
  have he (t : Fin xs.length) : xs.getD t.val 0 = xs[t.val] := by
    simp [List.getD, t.isLt]
  simp only [scheduleBound, p, v, he, Nat.cast_ofNat]

private theorem gadget_correct (m : ℕ) (xs : List ℕ) (hx : ∀ a ∈ xs, 0 < a) :
    UniformMachinesWeightedCompletionFeasible (gadget m xs) ↔ Partition.PartitionFeasible xs := by
  classical
  rw [gadget_feasible_form]
  by_cases hem : xs = []
  · subst xs
    simp only [List.length_nil, Partition.PartitionFeasible, List.sublist_nil,
      exists_eq_left, List.sum_nil, Nat.zero_mul]
    refine ⟨fun _ => trivial, fun _ => ⟨Fin.elim0, Fin.elim0, ?_, ?_, ?_⟩⟩
    · intro t; exact Fin.elim0 t
    · intro t; exact Fin.elim0 t
    · simp [bound]
  have hpos : 0 < xs.sum := List.sum_pos xs hx hem
  have hk : bound xs = xs.sum ^ 2 + 2 * (xs.map (· ^ 2)).sum := by
    simp [bound, Nat.ne_of_gt hpos]
  let p : Fin xs.length → ℚ := fun t => 2 * (xs[t.val] : ℚ)
  have hp (t : Fin xs.length) : 0 < p t := by
    exact mul_pos (by norm_num) (by exact_mod_cast hx xs[t.val] (List.getElem_mem t.isLt))
  have hsum : (∑ t, p t) = 2 * (xs.sum : ℚ) := by
    simp only [p, ← mul_sum]
    congr 1
    norm_cast
    rw [← List.sum_ofFn, List.ofFn_getElem]
  have hsq : (∑ t, p t ^ 2) = 4 * (((xs.map (fun a : ℕ => a ^ 2)).sum : ℕ) : ℚ) := by
    simp only [p, mul_pow, show (2 : ℚ) ^ 2 = 4 by norm_num, ← mul_sum]
    congr 1
    norm_cast
    rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map xs (fun a : ℕ => a ^ 2))
  have threshold : (∑ t, p t) ^ 2 + 2 * ∑ t, p t ^ 2 = 4 * (bound xs : ℚ) := by
    rw [hsum, hsq, hk]
    push_cast
    ring
  have part : (∃ c : Fin xs.length → Bool, 2 * (∑ t, if c t then p t else 0) = ∑ t, p t) ↔
      Partition.PartitionFeasible xs := by
    rw [hsum]
    have eq (c : Fin xs.length → Bool) :
        (∑ t, if c t then p t else 0) = 2 * ((∑ t, if c t then xs[t.val] else 0 : ℕ) : ℚ) := by
      push_cast
      rw [mul_sum]
      apply sum_congr rfl
      intro t _
      cases c t <;> simp [p]
    simp only [eq]
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨ys, hy, he⟩ := (selected_sum xs _).mp ⟨c, rfl⟩
      refine ⟨ys, hy, ?_⟩
      have hn : 2 * (∑ t, if c t then xs[t.val] else 0 : ℕ) = xs.sum := by
        have : (2 : ℚ) * (∑ t, if c t then xs[t.val] else 0 : ℕ) = xs.sum := by linarith
        exact_mod_cast this
      omega
    · rintro ⟨ys, hy, he⟩
      obtain ⟨c, hc⟩ := (selected_sum xs ys.sum).mpr ⟨ys, hy, rfl⟩
      refine ⟨c, ?_⟩
      rw [hc]
      have : (ys.sum : ℚ) * 2 = xs.sum := by exact_mod_cast he
      linarith
  rw [← part, ← two_machines_iff p hp]
  constructor
  · rintro ⟨μ, S, hd, hS, hc⟩
    let v : Fin xs.length → ℚ := fun t =>
      if (μ t).val < 2 then 1 else 1 / (bound xs + 1 : ℚ)
    have hv (t) : 0 < v t := by dsimp [v]; split <;> positivity
    change (∑ t, p t * (S t + p t / v t)) ≤ bound xs at hc
    have fast (t) : (μ t).val < 2 := by
      by_contra h
      have ht := (single_le_sum (f := fun t => p t * (S t + p t / v t))
        (fun u _ => mul_nonneg (hp u).le (add_nonneg (hS u)
          (div_nonneg (hp u).le (hv u).le))) (mem_univ t)).trans hc
      have hpt : 1 ≤ p t := by
        have := hx xs[t.val] (List.getElem_mem t.isLt)
        dsimp [p]
        have : (1 : ℚ) ≤ xs[t.val] := by exact_mod_cast this
        linarith
      dsimp [v] at ht
      rw [ite_eq_right h, div_div_eq_mul_div, div_one] at ht
      nlinarith [mul_nonneg (sub_nonneg.mpr hpt) (show (0 : ℚ) ≤ bound xs by positivity),
        mul_nonneg (hp t).le (hS t)]
    refine ⟨fun t => decide ((μ t).val = 0), S, hS, ?_, ?_⟩
    · intro t u hne he
      have heμ : μ t = μ u := by
        apply Fin.ext
        have ht := fast t
        have hu := fast u
        simp only [decide_eq_decide] at he
        omega
      simpa [fast, p] using hd t u hne heμ
    · have he (t) : v t = 1 := ite_eq_left (fast t)
      simp only [he, div_one] at hc
      rw [threshold]
      linarith
  · rintro ⟨c, S, hS, hd, hc⟩
    let μ : Fin xs.length → Fin (m - 2 + 1 + 1) :=
      fun t => ⟨if c t then 0 else 1, by split <;> omega⟩
    have fast (t) : (μ t).val < 2 := by dsimp [μ]; split <;> omega
    refine ⟨μ, S, ?_, hS, ?_⟩
    · intro t u hne he
      have hc' : c t = c u := by
        have he' := congrArg Fin.val he
        dsimp [μ] at he'
        cases ht : c t <;> cases hu : c u <;> simp_all
      simpa [fast, p] using hd t u hne hc'
    · simp only [fast, ite_true, div_one]
      rw [threshold] at hc
      change (∑ t, p t * (S t + p t)) ≤ bound xs
      linarith

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private theorem polyIdentity : IsPolyTime (id : List Bool → List Bool) :=
  polyFromRaw (polyBlocks [] (fun b => [b]) (fun _ => [])) unframeBits_encode

private theorem firstFrame_single (p : List Bool) : firstFrame (delimit p) = p := by
  simpa using firstFrame_delimit p []

private def emitStep (chunk : List Bool → List Bool) (s : List Bool) : List Bool :=
  let r := firstFrame (firstFrame s)
  if r.isEmpty then s else
    delimit (delimit (afterFrame r)) ++ (afterFrame s ++ chunk (firstFrame r))

private theorem emit_polynomial (chunk : List Bool → List Bool) (hc : IsPolyTime chunk)
    (hl : ∀ p, (chunk p).length ≤ 8 * p.length + 4) :
    ∃ F : List Bool → List Bool, IsPolyTime F ∧ ∀ xs : List ℕ,
      F (bitEncode xs) = xs.flatMap (fun a => chunk (encodeNat a)) := by
  let pending := fun s => firstFrame (firstFrame s)
  have hp : IsPolyTime pending := polyFirstFrame.comp polyFirstFrame
  have hs : IsPolyTime (emitStep chunk) :=
    polyIte (hp.comp polyIsEmpty) polyIdentity
      (polyPack ((hp.comp polyAfterFrame).comp polyDelimit)
        (polyAppend polyAfterFrame ((hp.comp polyFirstFrame).comp hc)))
  have hg (s : List Bool) : (bitEncode (emitStep chunk s)).length ≤
      (bitEncode s).length + 21 := by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have h₁ := length_frames s
    have h₂ := length_frames (firstFrame s)
    have h₃ := length_frames (firstFrame (firstFrame s))
    have h₄ := hl (firstFrame (firstFrame (firstFrame s)))
    dsimp [emitStep]
    split
    · omega
    · simp only [List.length_append, length_delimit]
      omega
  have run (xs : List ℕ) (acc : List Bool) (k : ℕ) (hk : xs.length ≤ k) :
      afterFrame ((emitStep chunk)^[k] (delimit (delimit (bitEncode xs)) ++ acc)) =
        acc ++ xs.flatMap (fun a => chunk (encodeNat a)) := by
    induction xs generalizing acc k with
    | nil =>
      have hfix : emitStep chunk (delimit (delimit (bitEncode ([] : List ℕ))) ++ acc) =
          delimit (delimit (bitEncode ([] : List ℕ))) ++ acc := by
        simp [emitStep, firstFrame_single, show bitEncode ([] : List ℕ) = [] from rfl]
      rw [Function.iterate_fixed hfix]
      simp
    | cons a xs ih =>
      cases k with
      | zero => simp at hk
      | succ k =>
        have layout : bitEncode (a :: xs) = delimit (encodeNat a) ++ bitEncode xs := rfl
        have hstep : emitStep chunk (delimit (delimit (bitEncode (a :: xs))) ++ acc) =
            delimit (delimit (bitEncode xs)) ++ (acc ++ chunk (encodeNat a)) := by
          have hne : delimit (encodeNat a) ≠ [] := by
            intro h
            have he := congrArg List.length h
            simp only [length_delimit, List.length_nil] at he
            omega
          simp [emitStep, layout, firstFrame_single, hne]
        rw [Function.iterate_succ_apply, hstep, ih _ _ (by simpa using hk)]
        simp [List.append_assoc]
  let init := fun s => delimit (delimit s)
  have hi : IsPolyTime init := polyDelimit.comp polyDelimit
  refine ⟨_, (hi.comp (hs.iterate 21 hg)).comp polyAfterFrame, fun xs => ?_⟩
  change afterFrame ((emitStep chunk)^[(bitEncode (init (bitEncode xs))).length + 1]
    (init (bitEncode xs))) = _
  have hn := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le
    (bitDecode_bitEncode xs)
  simpa [init] using run xs [] ((bitEncode (init (bitEncode xs))).length + 1) (by
    simp only [init, length_bitEncode_bits, length_delimit]
    omega)

private theorem square_chunk_bound (p : List Bool) :
    (delimit (encodeNat (decodeNat p ^ 2))).length ≤ 8 * p.length + 4 := by
  by_cases hem : p = []
  · subst p; decide
  have hlen := List.length_pos_iff.mpr hem
  have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.length_encodeNat] at h
  have hs : (decodeNat p ^ 2).size ≤ (decodeNat p).size + (decodeNat p).size := by
    rw [Nat.size_le, pow_add, pow_two]
    exact Nat.mul_self_lt_mul_self (Nat.lt_size_self _)
  simp only [length_delimit, BinaryNatEncoding.length_encodeNat]
  omega

private theorem encoded_list_flatMap (xs : List ℕ) :
    bitEncode xs = xs.flatMap (fun a => delimit (encodeNat a)) := by
  change ((xs.map encodeNat).map delimit).flatten = _
  simp [List.flatMap_def, List.map_map, Function.comp_def]

private theorem polyFilter : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ∀ xs : List ℕ, f (bitEncode xs) = bitEncode (xs.filter (· != 0)) := by
  obtain ⟨f, hf, ef⟩ := emit_polynomial (fun p => if p.isEmpty then [] else delimit p)
    (polyIte polyIsEmpty (polyConst []) polyDelimit) (by
      intro p
      split <;> simp only [List.length_nil, length_delimit] <;> omega)
  refine ⟨f, hf, fun xs => ?_⟩
  rw [ef, encoded_list_flatMap]
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha : (encodeNat a).isEmpty = true ↔ a = 0 := by
      rw [List.isEmpty_iff, ← List.length_eq_zero_iff, BinaryNatEncoding.length_encodeNat,
        Nat.size_eq_zero]
    simp only [List.flatMap_cons, ha, List.filter_cons, bne_iff_ne]
    rw [ih]
    by_cases h : a = 0 <;> simp [h]

private theorem polyRepeat {f : List Bool → List Bool} (hf : IsPolyTime f) (k : ℕ) :
    IsPolyTime (fun s => (List.replicate k (f s)).flatten) := by
  induction k with
  | zero => exact polyConst []
  | succ k ih => simpa [List.replicate_succ] using polyAppend hf ih

set_option maxHeartbeats 800000 in
-- Composing the arithmetic machines requires extra elaboration steps.
private theorem gadget_machine (m : ℕ) :
    ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ xs : List ℕ,
      f (bitEncode xs) = bitEncode (gadget m xs) := by
  have hdouble := (polyEncodeAdd polyIdentity polyIdentity).comp polyDelimit
  obtain ⟨jobs, hj, ej⟩ := emit_polynomial
    (fun p => delimit (encodeNat (decodeNat p + decodeNat p))) hdouble (by
      intro p
      by_cases hem : p = []
      · subst p; decide
      have hlen := List.length_pos_iff.mpr hem
      have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
      rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
        BinaryNatEncoding.length_encodeNat] at h
      have hs : (decodeNat p + decodeNat p).size ≤ (decodeNat p).size + 1 := by
        rw [Nat.size_le, pow_succ]
        have := Nat.lt_size_self (decodeNat p)
        omega
      simp only [length_delimit, BinaryNatEncoding.length_encodeNat]
      omega)
  have ejobs (xs : List ℕ) : jobs (bitEncode xs) = bitEncode (xs.map (2 * ·)) := by
    rw [ej, encoded_list_flatMap]
    simp [List.flatMap_map, decode_encodeNat, two_mul]
  obtain ⟨squares, hq, eq⟩ := emit_polynomial
    (fun p => delimit (encodeNat (decodeNat p ^ 2)))
    (by simpa only [Function.comp_def, id_eq, pow_two] using
      (polyEncodeMul polyIdentity polyIdentity).comp polyDelimit) square_chunk_bound
  have esquares (xs : List ℕ) :
      squares (bitEncode xs) = bitEncode (xs.map (· ^ 2)) := by
    rw [eq, encoded_list_flatMap]
    simp [List.flatMap_map, decode_encodeNat]
  let total := fun s => firstFrame (Partition.reduceToSubsetSum s)
  have ht : IsPolyTime total := Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp
    polyFirstFrame
  have et (xs : List ℕ) : total (bitEncode xs) = encodeNat xs.sum := by
    simp [total, Partition.reduceToSubsetSum, Cslib.Complexity.Karp.encodeSS]
  let threshold := fun s => if (total s).isEmpty then encodeNat 1 else
    encodeNat (decodeNat (total s) * decodeNat (total s) +
      (decodeNat (total (squares s)) + decodeNat (total (squares s))))
  have hk : IsPolyTime threshold := polyIte (ht.comp polyIsEmpty) (polyConst (encodeNat 1))
    (by simpa only [decode_encodeNat, Function.comp_def] using
      polyEncodeAdd (polyEncodeMul ht ht) (polyEncodeAdd (hq.comp ht) (hq.comp ht)))
  have ek (xs : List ℕ) : threshold (bitEncode xs) = encodeNat (bound xs) := by
    have hem : (encodeNat xs.sum).isEmpty = true ↔ xs.sum = 0 := by
      rw [List.isEmpty_iff, ← List.length_eq_zero_iff, BinaryNatEncoding.length_encodeNat,
        Nat.size_eq_zero]
    simp only [threshold, esquares, et, hem, decode_encodeNat]
    by_cases h : xs.sum = 0 <;> simp [h, bound, pow_two, two_mul]
  let slow := fun s => delimit (encodeNat 1) ++ encodeNat (decodeNat (threshold s) + 1)
  have hs : IsPolyTime slow := polyPack (polyConst (encodeNat 1))
    (by simpa using polyEncodeAdd hk (polyConst (encodeNat 1)))
  let rates := fun s => delimit (bitEncode ((1, 1) : ℕ × ℕ)) ++
    (delimit (bitEncode ((1, 1) : ℕ × ℕ)) ++
      (List.replicate (m - 2) (delimit (slow s))).flatten)
  have hr : IsPolyTime rates := polyAppend (polyConst _)
    (polyAppend (polyConst _) (polyRepeat (hs.comp polyDelimit) (m - 2)))
  have er (xs : List ℕ) : rates (bitEncode xs) =
      bitEncode ((1, 1) :: (1, 1) :: List.replicate (m - 2) ((1, bound xs + 1) : ℕ × ℕ)) := by
    simp only [rates, slow, ek, decode_encodeNat]
    change _ = (((((1, 1) :: (1, 1) ::
      List.replicate (m - 2) (1, bound xs + 1) : List (ℕ × ℕ)).map bitEncode).map
        delimit).flatten)
    simp only [List.map_cons, List.map_replicate, List.flatten_cons]
    have ep (a b : ℕ) : bitEncode (a, b) =
        delimit (encodeNat a) ++ encodeNat b := rfl
    simp only [ep]
  refine ⟨_, polyPack (polyPack hj (polyPack hr hk)) hj, fun xs => ?_⟩
  simp only [ejobs, er, ek]
  rfl

/-- **SAT reduces to UNIFORM PARALLEL MACHINE SCHEDULING, total weighted completion time
(`Qm||Σw_iC_i`), for every fixed number `m ≥ 2` of machines.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust, class "Parallel machine problems without
preemption"; Lenstra, Rinnooy Kan and Brucker (1977), Theorem 3(b); Bruno, Coffman and Sethi
(1974); Garey and Johnson (1979), [SS13]. -/
public theorem satDec_polyManyOneRed_uniformMachinesWeightedCompletion (m : ℕ) (hm : 2 ≤ m) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (uniformMachinesWeightedCompletionDec m)
    := by
  classical
  obtain ⟨g, hg, eg⟩ := Cslib.Complexity.Karp.subsetSumDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  obtain ⟨clean, hclean, eclean⟩ := polyFilter
  obtain ⟨f, hf, ef⟩ := gadget_machine m
  refine ⟨_, ((hg.comp Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum).comp
    hclean).comp hf, fun x => ?_⟩
  have canonical : ∃ xs : List ℕ, Partition.reduceFromSubsetSum (g x) = bitEncode xs := by
    unfold Partition.reduceFromSubsetSum
    split <;> exact ⟨_, rfl⟩
  obtain ⟨xs, he⟩ := canonical
  have hpos : ∀ a ∈ xs.filter (· != 0), 0 < a := by
    intro a ha
    have := (List.mem_filter.mp ha).2
    simp only [bne_iff_ne] at this
    omega
  rw [eg, Partition.reduceFromSubsetSum_correct, Function.comp_apply, Function.comp_apply,
    Function.comp_apply, he, eclean, ef, Bool.eq_iff_iff, Partition.partitionDec_bitEncode]
  simp only [uniformMachinesWeightedCompletionDec, bitDecode_bitEncode, decide_eq_true_eq,
    gadget_wellFormed m hm _ hpos, true_and, gadget_correct m _ hpos,
    remove_zero_partition]

end MetaMathlibExt.Complexity.NPComplete.UniformMachinesWeightedCompletion
