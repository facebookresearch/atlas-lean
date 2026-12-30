/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Scheduling.ProjectNetwork.JobSplitting
public import CSLibExt.Complexity.NPComplete.RcpspTimeWindowsFeasibilityDefs

/-! # Project schedules with integer start windows -/

@[expose] public section

namespace Cslib.Scheduling.ProjectNetwork

open Finset
open MetaMathlibExt.Complexity.NPComplete.RcpspTimeWindowsFeasibility

/-- **Project data with start windows.** A finite nonempty job set and a finite, possibly
empty, resource set are given. Durations are positive integers. Each job has nonnegative
integer earliest and latest starts, in that order. Precedence pairs are arbitrary.
Each renewable resource has a constant nonnegative integer capacity, and the demand of
each job for each resource is a nonnegative integer.

Source: [C. Artigues, *On the strength of time-indexed formulations for the
resource-constrained project scheduling problem* (HAL version 1, §1 (positive durations,
integer windows and demands) and §2.1,
constraints (2)–(6))][artigues2017strength] (not read; unverified). -/
structure WindowedProject (J R : Type*) [Fintype J] [Nonempty J] [Fintype R] where
  /-- The edge from $i$ to $j$ requires $i$ to finish before or at the start of $j$. -/
  precedence : Digraph J
  /-- Duration of each job in periods. -/
  duration : J → ℕ
  /-- Every job occupies at least one period. -/
  duration_pos : ∀ j, 0 < duration j
  /-- Earliest allowed start. -/
  earliest : J → ℕ
  /-- Latest allowed start. -/
  latest : J → ℕ
  /-- Start windows are nonempty. -/
  window : ∀ j, earliest j ≤ latest j
  /-- Available amount of each resource in each period. -/
  capacity : R → ℕ
  /-- Demand per active period. -/
  demand : J → R → ℕ

variable {J R : Type*} [Fintype J]

/-- **Active jobs.** Given nonnegative integer durations $p$ and integer starts $s$,
job $j$ runs in exactly the integer periods $s_j\le u<s_j+p_j$.

Source: [S. Demassey, C. Artigues and P. Michelon, *Constraint-Propagation-Based Cutting
Planes: An Application to the Resource-Constrained Project Scheduling Problem*
(HAL version 1, §2, pp. 2–3 of the manuscript (precedence and the half-open activity
convention))][demasseyArtiguesMichelon2005cutting] (not read; unverified). -/
def activeJobs (p : J → ℕ) (s : J → ℤ) (u : ℤ) : Finset J :=
  univ.filter fun j ↦ s j ≤ u ∧ u < s j + p j

/-- On the activity list of a time-lag instance, the integer active set for natural starts
and a natural period agrees with the activities in process. No lag or resource test is needed.
Derived here. -/
lemma activeJobs_eq_inProcess (I : RcpspTimeWindowsFeasibilityInstance)
    (s : Fin I.1.length → ℕ) (u : ℕ) :
    activeJobs (fun j ↦ (I.1.get j).1) (fun j ↦ s j) u = inProcess I s u := by
  ext j
  simp only [activeJobs, inProcess, mem_filter, mem_univ, true_and]
  omega

namespace WindowedProject

variable [Nonempty J] [Fintype R] (P : WindowedProject J R) (s : J → ℤ)

/-- **Project schedules with integer start windows.** A nonpreemptive schedule assigns
one integer start to each job. It is feasible when every start lies in its closed window,
each predecessor finishes at or before its successor starts, and at every nonnegative
integer period the sum of active demands for each renewable resource is at most its capacity.
A job contributes at its start but not at completion.

Source: [C. Artigues, *On the strength of time-indexed formulations for the
resource-constrained project scheduling problem* (HAL version 1, §1 (positive durations,
integer windows and demands) and §2.1,
constraints (2)–(6))][artigues2017strength] (not read; unverified).

Source: [S. Demassey, C. Artigues and P. Michelon,
*Constraint-Propagation-Based Cutting Planes: An Application to the Resource-Constrained
Project Scheduling Problem* (HAL version 1, §2, pp. 2–3 of the manuscript (precedence and
the half-open activity convention))][demasseyArtiguesMichelon2005cutting] (not read; unverified). -/
def Feasible : Prop :=
  (∀ j, (P.earliest j : ℤ) ≤ s j ∧ s j ≤ P.latest j) ∧
  (∀ i j, P.precedence.Adj i j → s i + P.duration i ≤ s j) ∧
  ∀ r (u : ℤ), 0 ≤ u → ∑ j ∈ activeJobs P.duration s u, P.demand j r ≤ P.capacity r

/-- For any integer start vector, each job is active at its start and inactive at completion.
This uses positivity of the durations, not feasibility. Derived here. -/
lemma activeJobs_endpoints (j : J) :
    j ∈ activeJobs P.duration s (s j) ∧ j ∉ activeJobs P.duration s (s j + P.duration j) := by
  simp [activeJobs, P.duration_pos]

/-- Feasibility is equivalent to keeping the integer windows, checking precedence on natural
start ticks, and testing capacities only in periods below the latest possible finish
$\max_j(\ell_j+p_j)$. The windows exclude negative starts before conversion to ticks.
Derived here. -/
lemma feasible_iff : P.Feasible s ↔
    (∀ j, (P.earliest j : ℤ) ≤ s j ∧ s j ≤ P.latest j) ∧
    IsPrecedenceFeasible P.precedence P.duration (fun j ↦ (s j).toNat) ∧
    ∀ r (t : Fin (projectFinish P.duration P.latest)),
      ∑ j ∈ activeJobs P.duration s t.val, P.demand j r ≤ P.capacity r := by
  unfold Feasible
  refine and_congr_right fun hw ↦ and_congr ?_ ?_
  · have hn (j : J) : 0 ≤ s j := (Int.natCast_nonneg _).trans (hw j).1
    have edge (i j : J) : (s i).toNat + P.duration i ≤ (s j).toNat ↔
        s i + P.duration i ≤ s j := by
      rw [← Int.ofNat_le, Nat.cast_add, Int.toNat_of_nonneg (hn i), Int.toNat_of_nonneg (hn j)]
    exact ⟨fun h i j hij ↦ (edge i j).mpr (h i j hij), fun h i j hij ↦ (edge i j).mp (h hij)⟩
  · refine ⟨fun h r t ↦ h r t.val (Int.natCast_nonneg _), ?_⟩
    intro h r u hu
    by_cases ht : u.toNat < projectFinish P.duration P.latest
    · simpa only [Int.toNat_of_nonneg hu] using h r ⟨u.toNat, ht⟩
    have empty : activeJobs P.duration s u = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      have hrun := (mem_filter.mp hj).2.2
      have hfinish : P.latest j + P.duration j ≤ projectFinish P.duration P.latest :=
        le_sup (f := fun i ↦ P.latest i + P.duration i) (mem_univ j)
      have := (hw j).2
      omega
    simp [empty]

end WindowedProject

end Cslib.Scheduling.ProjectNetwork
