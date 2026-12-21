/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Scheduling.OpenShop.TwoMachine
public import CSLibExt.Complexity.NPComplete.OpenShopSchedulingDefs
import Mathlib.Tactic.FinCases

/-!
# Two-machine threshold for the existing open-shop predicate

The decision encoding asks for injective start times on each processor, including for
zero-duration operations. For positive lengths injectivity follows from capacity. In
that case the start-time predicate and the ordinary half-open model coincide; no release
dates, maintenance intervals or fixed machine order are added.
-/

public section

namespace Cslib.Scheduling.TwoMachineOpenShop.Decision

open MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopScheduling
open MetaMathlibExt.Complexity.NPComplete.OpenShopScheduling

/-- **Two machine rows as an encoded schedule.** Machine zero is the first row and
machine one the second row, with the same original job indices as the input.

Source: the two-machine model of H. Lu, Y. Yuan, X. Liu, X. Han and Y. Zhou, *An FPTAS for
Two-Machine Open-Shop Scheduling with a Single Unavailability Interval*, arXiv:2609.11693v1
(2026), [§1, p. 2](https://arxiv.org/pdf/2609.11693v1#page=2), instantiated at the existing
open-shop encoding. -/
@[expose] def starts {n : ℕ} (P : Plan n) (m : Fin 2) : Fin n → ℕ :=
  if m = 0 then P.left else P.right

private theorem row_inj {n} (s p : Fin n → ℕ) (pos : ∀ i, 0 < p i)
    (sep : ∀ i j, i ≠ j → Apart (s i) (p i) (s j) (p j)) : Function.Injective s := by
  intro i j e; by_contra ne; have h := sep i j ne; have := pos i; have := pos j
  unfold Apart at h; omega

private theorem row_noOverlap {n} (s p : Fin n → ℕ) (pos : ∀ i, 0 < p i)
    (sep : ∀ i j, i ≠ j → Apart (s i) (p i) (s j) (p j)) :
    ∀ i j, s i < s j → s i + p i ≤ s j := by
  intro i j lt; have diff : i ≠ j := fun eq => lt.ne (congrArg s eq)
  have h := sep i j diff; have := pos i; have := pos j
  unfold Apart at h; omega

/-- **Convert a positive-duration feasible witness to the original predicate.** This
produces a concrete start function satisfying the actual per-machine injectivity,
nonoverlap, job disjointness and deadline constraints, not only its existence.

Source: proved here for the classical model cited by H. Lu, Y. Yuan, X. Liu, X. Han and Y. Zhou,
*An FPTAS for Two-Machine Open-Shop Scheduling with a Single Unavailability Interval*,
arXiv:2609.11693v1 (2026), [§1](https://arxiv.org/pdf/2609.11693v1#page=2), using the
repository's open-shop schedule. -/
theorem to_schedule (jobs : List (List ℕ)) (D : ℕ) (P : Plan jobs.length)
    (pos : ∀ j, 0 < taskLength (2, jobs, D) 0 j ∧ 0 < taskLength (2, jobs, D) 1 j)
    (ok : Fits (taskLength (2, jobs, D) 0) (taskLength (2, jobs, D) 1) P D) :
    IsOpenShopSchedule (2, jobs, D) (starts P) := by
  obtain ⟨l,r,s,stop⟩ := ok; let a := taskLength (2, jobs, D) 0; let b := taskLength (2, jobs, D) 1
  have li := row_inj P.left a (fun j => (pos j).1) l
  have ri := row_inj P.right b (fun j => (pos j).2) r
  have ls := row_noOverlap P.left a (fun j => (pos j).1) l
  have rs := row_noOverlap P.right b (fun j => (pos j).2) r
  refine ⟨?_,?_,?_,?_⟩
  · intro m; change Fin 2 at m; fin_cases m <;> first | exact li | exact ri
  · intro m j k; change Fin 2 at m; fin_cases m <;> first | exact ls k j | exact rs k j
  · intro j p q diff; change Fin 2 at p q; fin_cases p <;> fin_cases q <;>
      first | exact (diff rfl).elim | exact (apart_iff ..).mp (s j)
            | exact ((apart_iff ..).mp (s j)).symm
  · intro m j; change Fin 2 at m; fin_cases m <;> first | exact (stop j).1 | exact (stop j).2

/-- **An encoded schedule is feasible on the ordinary two-machine shop.** Read its
rows at zero and one. This implication needs no positive-length hypothesis. In the reverse
direction a zero-length operation may share a start or lie strictly inside another operation
on its machine. The encoding forbids the former by injectivity and the latter by its rule for
strictly ordered starts; empty half-open intervals allow both.

Source: proved here for the original two-machine model in H. Lu, Y. Yuan, X. Liu, X. Han and Y.
Zhou, *An FPTAS for Two-Machine Open-Shop Scheduling with a Single Unavailability Interval*,
arXiv:2609.11693v1 (2026), [§1](https://arxiv.org/pdf/2609.11693v1#page=2). -/
theorem of_schedule (jobs : List (List ℕ)) (D : ℕ) (σ : Fin 2 → Fin jobs.length → ℕ)
    (ok : IsOpenShopSchedule (2, jobs, D) σ) :
    Fits (taskLength (2, jobs, D) 0) (taskLength (2, jobs, D) 1) ⟨σ 0,σ 1⟩ D := by
  obtain ⟨inj,seq,job,deadline⟩ := ok
  have row (p : Fin 2) (i j : Fin jobs.length) (ne : i ≠ j) :
      Apart (σ p i) (taskLength (2, jobs, D) p i) (σ p j) (taskLength (2, jobs, D) p j) := by
    rcases lt_or_gt_of_ne (fun eq => ne (inj p eq)) with lt | gt
    · exact Or.inr (.inr (.inl (seq p j i lt)))
    · exact Or.inr (.inr (.inr (seq p i j gt)))
  exact ⟨row 0,row 1,fun j => (apart_iff ..).mpr (job j 0 1 (by change (0 : Fin 2) ≠ 1; decide)),
    fun j => ⟨deadline 0 j,deadline 1 j⟩⟩

/-- **Sharp threshold for `OpenShopSchedulingFeasible`.** With two processors and
positive lengths, the existing decision predicate is true exactly when its deadline
covers both machine loads and every original job's combined duration. The decision
model's separate well-formedness convention still requires precisely two entries per
job and a positive deadline. No equality of the two machine permutations is required.

Source: exact bridge proved here for the Gonzalez–Sahni two-machine optimum referenced in H. Lu,
Y. Yuan, X. Liu, X. Han and Y. Zhou, *An FPTAS for Two-Machine Open-Shop Scheduling with a
Single Unavailability Interval*, arXiv:2609.11693v1 (2026), [§1, p.
2](https://arxiv.org/pdf/2609.11693v1#page=2). Reference: T. Gonzalez and S. Sahni, *Open shop
scheduling to minimize finish time*, J. ACM 23 (1976), 665–679 (not read; unverified). -/
theorem feasible_iff (jobs : List (List ℕ)) (D : ℕ)
    (pos : ∀ j, 0 < taskLength (2, jobs, D) 0 j ∧ 0 < taskLength (2, jobs, D) 1 j) :
    OpenShopSchedulingFeasible (2, jobs, D) ↔
      horizon (taskLength (2, jobs, D) 0) (taskLength (2, jobs, D) 1) ≤ D := by
  constructor
  · rintro ⟨σ,ok⟩; exact lower_bound (of_schedule jobs D σ ok)
  · intro budget; obtain ⟨P,ok⟩ := (deadline_iff _ _ D).mpr budget
    exact ⟨starts P,to_schedule jobs D P pos ok⟩

end Cslib.Scheduling.TwoMachineOpenShop.Decision
