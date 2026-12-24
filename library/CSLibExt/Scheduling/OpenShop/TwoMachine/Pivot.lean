/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Scheduling.OpenShop.TwoMachine.Model
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# One pivot and two operation orders

Normalize the machines so that the pivot's first operation is its shorter one. The pivot
maximizes the shorter operation among all jobs. Put it last on machine one and first on
machine two. All other jobs use the same order on both machines: first the jobs with
`a ≤ b`, then those with `a > b`, breaking ties by original ID. Pack their first-machine
work from the left and their second-machine work from the right of the horizon.
-/

public section

namespace Cslib.Scheduling.TwoMachineOpenShop
open Finset
variable {n : ℕ}

/-- **Stable rank for nonpivot jobs.** The first group consists of jobs whose operation
on machine one is no longer than their operation on machine two. Within each group use
original index order, without requiring Johnson sorting or exchanging any operations.

Source: a pivot construction verified here for the Gonzalez–Sahni classical open-shop result
discussed by H. Lu, Y. Yuan, X. Liu, X. Han and Y. Zhou, *An FPTAS for Two-Machine Open-Shop
Scheduling with a Single Unavailability Interval*, arXiv:2609.11693v1 (2026), [§1, p.
2](https://arxiv.org/pdf/2609.11693v1#page=2). Reference: T. Gonzalez and S. Sahni, *Open shop
scheduling to minimize finish time*, J. ACM 23 (1976), 665–679 (not read; unverified). -/
@[expose] def rank (a b : Fin n → ℕ) (i : Fin n) := if a i ≤ b i then i.val else n+i.val

private theorem rank_inj (a b : Fin n → ℕ) : Function.Injective (rank a b) := by
  intro i j eq; unfold rank at eq; apply Fin.ext; split at eq <;> split at eq <;>
    have := i.isLt <;> have := j.isLt <;> omega

/-- **Duration already assigned in a ranked row.** Sum the original durations of other
selected jobs strictly earlier in the specified ranking.

Source: schedule representation here for the classical open shop in H. Lu, Y. Yuan, X. Liu, X.
Han and Y. Zhou, *An FPTAS for Two-Machine Open-Shop Scheduling with a Single Unavailability
Interval*, arXiv:2609.11693v1 (2026), [§1, p. 2](https://arxiv.org/pdf/2609.11693v1#page=2). -/
@[expose] def priorLoad (ρ p : Fin n → ℕ) (V : Finset (Fin n)) (i : Fin n) :=
  ∑ q ∈ V.filter (fun q => ρ q < ρ i), p q
private def after (ρ p : Fin n → ℕ) (V : Finset (Fin n)) (i : Fin n) :=
  ∑ q ∈ V.filter (fun q => ρ i < ρ q), p q

private theorem partition (ρ p : Fin n → ℕ) (inj : Function.Injective ρ) (V : Finset (Fin n))
    {i : Fin n} (mem : i ∈ V) : priorLoad ρ p V i + p i + after ρ p V i = ∑ q ∈ V, p q := by
  have middle : (∑ j ∈ V, if j = i then p j else 0) = p i := by
    rw [sum_eq_single_of_mem i mem]; · simp
    intro b _ neq; simp [neq]
  rw [← middle]; simp only [priorLoad,after,sum_filter,← sum_add_distrib]
  apply sum_congr rfl; intro j _; by_cases eq : j = i
  · simp [eq]
  · rcases lt_or_gt_of_ne (fun h => eq (inj h)) with lt | gt
    · simp [lt,not_lt_of_gt lt,eq]
    · simp [gt,not_lt_of_gt gt,eq]

private theorem consecutive (ρ p : Fin n → ℕ) (V : Finset (Fin n)) {i j : Fin n}
    (mi : i ∈ V) (lt : ρ i < ρ j) : priorLoad ρ p V i + p i ≤ priorLoad ρ p V j := by
  have fresh : i ∉ V.filter (fun q => ρ q < ρ i) := by simp
  rw [priorLoad,add_comm,← sum_insert fresh]; apply sum_le_sum_of_subset_of_nonneg _ (by simp)
  exact insert_subset (mem_filter.mpr ⟨mi,lt⟩) (fun _ m =>
    mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.trans lt⟩)

/-- **Schedule in normalized pivot orientation.** Machine one ends with the pivot;
machine two starts with it. Its two operations are separated by the job-load bound.
The nonpivot blocks have opposite alignment, so slack need not be allocated by search.

Source: construction for the classical two-machine open shop of Gonzalez and Sahni; see H. Lu,
Y. Yuan, X. Liu, X. Han and Y. Zhou, *An FPTAS for Two-Machine Open-Shop Scheduling with a
Single Unavailability Interval*, arXiv:2609.11693v1 (2026),
[§1](https://arxiv.org/pdf/2609.11693v1#page=2), for the model and attribution. Reference: T.
Gonzalez and S. Sahni, *Open shop scheduling to minimize finish time*, J. ACM 23 (1976), 665–679
(not read; unverified). -/
@[expose] def pivotPlan (a b : Fin n → ℕ) (k : Fin n) (T : ℕ) : Plan n :=
  let V := univ.erase k; let ρ := rank a b
  ⟨fun i => if i=k then T-a k else priorLoad ρ a V i,
   fun i => if i=k then 0 else T-(∑ j ∈ V, b j) + priorLoad ρ b V i⟩

/-- **The pivot construction attains any feasible load bound.** A pivot whose shorter
operation is on machine one dominates every other shorter operation. For each first-group
job compare the two prefixes; for each second-group job compare their suffixes. Thus all
nonpivot jobs finish on machine one before starting on machine two, whereas the pivot
uses the opposite route.

Source: feasibility proof given here for the Gonzalez–Sahni result cited by H. Lu, Y. Yuan, X.
Liu, X. Han and Y. Zhou, *An FPTAS for Two-Machine Open-Shop Scheduling with a Single
Unavailability Interval*, arXiv:2609.11693v1 (2026), [§1, p.
2](https://arxiv.org/pdf/2609.11693v1#page=2). Reference: T. Gonzalez and S. Sahni, *Open shop
scheduling to minimize finish time*, J. ACM 23 (1976), 665–679 (not read; unverified). -/
theorem pivot_fits (a b : Fin n → ℕ) (k : Fin n) (T : ℕ) (left : a k ≤ b k)
    (big : ∀ i, min (a i) (b i) ≤ a k) (room : horizon a b ≤ T) :
    Fits a b (pivotPlan a b k T) T := by
  let V := (univ : Finset (Fin n)).erase k; let ρ := rank a b
  let A := ∑ j ∈ V, a j; let B := ∑ j ∈ V, b j
  obtain ⟨ma,mb,job⟩ := (horizon_le a b T).mp room
  have la : a k + A ≤ T := (add_sum_erase univ a (mem_univ k)).trans_le ma
  have lb : b k + B ≤ T := (add_sum_erase univ b (mem_univ k)).trans_le mb
  have pj := job k; have inj : Function.Injective ρ := rank_inj a b
  have mem {i : Fin n} (ne : i ≠ k) : i ∈ V := mem_erase.mpr ⟨ne,mem_univ _⟩
  have lrow {i} (ne : i ≠ k) := partition ρ a inj V (mem ne)
  have rrow {i} (ne : i ≠ k) := partition ρ b inj V (mem ne)
  have normA (i : Fin n) (ne : i ≠ k) : (pivotPlan a b k T).left i = priorLoad ρ a V i :=
    ite_eq_right ne
  have normB (i : Fin n) (ne : i ≠ k) : (pivotPlan a b k T).right i = T-B + priorLoad ρ b V i :=
    ite_eq_right ne
  have pkA : (pivotPlan a b k T).left k = T-a k := ite_eq_left rfl
  have pkB : (pivotPlan a b k T).right k = 0 := ite_eq_left rfl
  constructor
  · intro i j diff; unfold Apart
    by_cases ik : i = k
    · subst i; rw [pkA,normA _ (Ne.symm diff)]; have := lrow (Ne.symm diff)
      change _ = A at this; omega
    by_cases jk : j = k
    · subst j; rw [pkA,normA _ diff]; have := lrow diff; change _ = A at this; omega
    rw [normA _ ik,normA _ jk]; rcases lt_or_gt_of_ne (fun e => diff (inj e)) with lt | gt
    · exact Or.inr (.inr (.inl (consecutive ρ a V (mem ik) lt)))
    · exact Or.inr (.inr (.inr (consecutive ρ a V (mem jk) gt)))
  constructor
  · intro i j diff; unfold Apart
    by_cases ik : i = k
    · subst i; rw [pkB,normB _ (Ne.symm diff)]; omega
    by_cases jk : j = k
    · subst j; rw [pkB,normB _ diff]; omega
    rw [normB _ ik,normB _ jk]; rcases lt_or_gt_of_ne (fun e => diff (inj e)) with lt | gt
    · have := consecutive ρ b V (mem ik) lt; omega
    · have := consecutive ρ b V (mem jk) gt; omega
  constructor
  · intro i; by_cases ik : i = k
    · subst i; rw [pkA,pkB]; unfold Apart; omega
    rw [normA _ ik,normB _ ik]; apply Or.inr; apply Or.inr; apply Or.inl
    by_cases first : a i ≤ b i
    · have cheap : a i ≤ a k := min_eq_left first ▸ big i
      have pre : priorLoad ρ a V i ≤ priorLoad ρ b V i := by
        apply sum_le_sum; intro j h
        have prior := (mem_filter.mp h).2; change rank a b j < rank a b i at prior
        by_contra! bad; simp [rank,first,not_le_of_gt bad] at prior; have := i.isLt; omega
      omega
    · have cheap : b i ≤ a k := min_eq_right (le_of_not_ge first) ▸ big i
      have suf : after ρ b V i ≤ after ρ a V i := by
        apply sum_le_sum; intro j h
        have later := (mem_filter.mp h).2; change rank a b i < rank a b j at later
        by_contra! bad; simp [rank,first,bad.le] at later; have := j.isLt; omega
      have aa := lrow ik; have bb := rrow ik; change _ = A at aa; change _ = B at bb; omega
  · intro i; by_cases ik : i = k
    · subst i; rw [pkA,pkB]; omega
    · rw [normA _ ik,normB _ ik]; have aa := lrow ik; have bb := rrow ik
      change _ = A at aa; change _ = B at bb; omega

end Cslib.Scheduling.TwoMachineOpenShop
