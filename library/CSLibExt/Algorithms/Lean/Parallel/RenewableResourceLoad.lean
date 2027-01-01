/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Parallel.PrecedenceScheduling
public import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingDefs
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Order.Interval.Set.Defs

/-!
# Active set and renewable resource load

Activities occupy half-open intervals of real time. The load of a resource changes by
the demand of activities starting since the previous observation less the demand of
those finishing in the same period. Simultaneous events are allowed.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Parallel

open Finset
open scoped NNReal

variable {I K : Type*} [Fintype I] (p : I → ℝ≥0) (s : I → ℝ) (b : I → K → ℝ≥0)

/-- The active set of a finite family of nonpreemptive activities at real time `t`.
Activity `i` runs from its start `s i` up to but excluding its finish `s i + p i`,
where its duration `p i` is a nonnegative real. The real-time convention follows the first
paragraph of *Event-time checks for resource feasibility*. The page cites the half-open
convention on an integer horizon in the following work.

Source: [O. Koné, C. Artigues, P. Lopez and M. Mongeau, *Event-based MILP models for
resource-constrained project scheduling problems* (author version with separate pagination,
§1.1, pp. 3–4, (2))][kone2011eventbasedauthor] (not read; unverified). -/
noncomputable def activeSet (t : ℝ) : Finset I :=
  univ.filter fun i => s i ≤ t ∧ t < s i + p i

/-- The load of renewable resource `k` at real time `t` is the sum of the constant
nonnegative demands `b i k` of the activities active at `t`. The real times, real demands and
load formula follow the first paragraph of *Event-time checks for resource feasibility*.
The page cites the following work for the resource constraint on an integer horizon.

Source: [O. Koné, C. Artigues, P. Lopez and M. Mongeau, *Event-based MILP models for
resource-constrained project scheduling problems* (author version with separate pagination,
§1.1, pp. 3–4, (2))][kone2011eventbasedauthor] (not read; unverified).

Source: [O. Koné, C. Artigues, P. Lopez and M. Mongeau, *Event-based MILP models for
resource-constrained project scheduling problems* (Computers & Operations Research
38(1), 2011, pp. 3–13)][kone2011eventbased] (not read; unverified). -/
noncomputable def resourceLoad (k : K) (t : ℝ) : ℝ :=
  ∑ i ∈ activeSet p s t, (b i k : ℝ)

/-- An activity is active exactly on its half-open execution interval.
This is `Finset.mem_filter_univ` applied to the activity predicate at time `t`. -/
@[simp] theorem mem_activeSet (i : I) (t : ℝ) :
    i ∈ activeSet p s t ↔ t ∈ Set.Ico (s i) (s i + p i) :=
  Finset.mem_filter_univ (p := fun j => s j ≤ t ∧ t < s j + p j) i

/-- An activity is active at its start if and only if its duration is positive. -/
theorem mem_activeSet_start_iff (i : I) : i ∈ activeSet p s (s i) ↔ 0 < p i := by
  simp

/-- An activity is inactive at its finish. -/
theorem notMem_activeSet_finish (i : I) : i ∉ activeSet p s (s i + p i) := by
  simp

/-- An activity of zero duration is never active. -/
theorem notMem_activeSet_of_duration_eq_zero (i : I) (hi : p i = 0) (t : ℝ) :
    i ∉ activeSet p s t := by
  simp [hi]

/-- If the active set is empty, every resource has zero load. -/
theorem resourceLoad_eq_zero_of_activeSet_eq_empty (k : K) {t : ℝ}
    (h : activeSet p s t = ∅) : resourceLoad p s b k t = 0 := by
  simp [resourceLoad, h]

/-- A schedule without activities has zero load on every resource at every time.
This is `Finset.sum_of_isEmpty` applied to the sum of active demands. -/
theorem resourceLoad_of_isEmpty [IsEmpty I] (k : K) (t : ℝ) : resourceLoad p s b k t = 0 := by
  unfold resourceLoad
  exact Finset.sum_of_isEmpty _

/-- From `t` to `u ≥ t`, the change in load of resource `k` equals the demand starting
in `(t, u]` minus the demand finishing in `(t, u]`. Each simultaneous start and finish
contributes to its respective sum, so a zero-duration activity cancels out. -/
theorem resourceLoad_sub (k : K) {t u : ℝ} (htu : t ≤ u) :
    resourceLoad p s b k u - resourceLoad p s b k t =
      (∑ i with t < s i ∧ s i ≤ u, (b i k : ℝ)) -
        ∑ i with t < s i + p i ∧ s i + p i ≤ u, (b i k : ℝ) := by
  simp only [resourceLoad, activeSet, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have h : s i ≤ s i + p i := le_add_of_nonneg_right (p i).coe_nonneg
  split_ifs <;> grind

/-- At natural times with natural durations and starts, the active set is exactly the
set of jobs counted by `slotLoad`. -/
theorem activeSet_natCast (p s : I → ℕ) (t : ℕ) :
    activeSet (fun i => p i) (fun i => s i) t =
      univ.filter fun i => s i ≤ t ∧ t < s i + p i := by
  ext i
  simp only [mem_activeSet, Set.mem_Ico, mem_filter, mem_univ, true_and, NNReal.coe_natCast,
    ← Nat.cast_add, Nat.cast_le, Nat.cast_lt]

open MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedScheduling in
/-- For the unit-length tasks of a resource-constrained scheduling instance, the
active set at a natural time is the instance's set of running tasks. -/
theorem activeSet_eq_running (a : ResourceConstrainedSchedulingInstance)
    (s : Task a → ℕ) (t : ℕ) :
    activeSet (fun _ => 1) (fun i => s i) t = running a s t := by
  simpa only [Nat.cast_one, running] using activeSet_natCast (fun _ => 1) s t

/-- At natural times with natural durations and starts, the load of a resource for
which every job requires one unit is the number of jobs in the slot. -/
theorem resourceLoad_eq_slotLoad (p s : I → ℕ) (k : K) (h : ∀ i, b i k = 1) (t : ℕ) :
    resourceLoad (fun i => p i) (fun i => s i) b k t = slotLoad p s t := by
  simp [resourceLoad, activeSet_natCast, h, slotLoad]

end Cslib.Algorithms.Lean.Parallel
