/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open scoped NNReal

namespace ClusterTaskPlacement

structure Problem (Machine Resource Constraint Task : Type*) where
  machines : List Machine
  machines_nodup : machines.Nodup
  hardConstraint : Machine → Constraint → Prop
  demand : Resource → ℝ≥0
  free : Machine → Resource → ℝ≥0
  resident : Machine → List Task
  resident_nodup : ∀ m, (resident m).Nodup
  priority : Task → ℕ
  pendingPriority : ℕ
  usage : Task → Resource → ℝ≥0
  canEvict : Machine → Task → Bool

def evictable {Machine Resource Constraint Task : Type*}
    (p : Problem Machine Resource Constraint Task) (m : Machine) : List Task :=
  (p.resident m).filter (fun t =>
    p.canEvict m t && decide (p.priority t < p.pendingPriority))

def capacityAfter {Machine Resource Constraint Task : Type*}
    (p : Problem Machine Resource Constraint Task) (m : Machine)
    (evicted : List Task) (j : Resource) : ℝ≥0 :=
  p.free m j + (evicted.map (fun t => p.usage t j)).sum

def Feasible {Machine Resource Constraint Task : Type*}
    (p : Problem Machine Resource Constraint Task) (m : Machine) : Prop :=
  (∀ h, p.hardConstraint m h) ∧
    ∀ j, p.demand j ≤ capacityAfter p m (evictable p m) j

noncomputable def feasibleCount {Machine Resource Constraint Task : Type*}
    (p : Problem Machine Resource Constraint Task) (examined : List Machine) : ℕ := by
  classical
  exact examined.countP (fun m => decide (Feasible p m))

def Examination {Machine Resource Constraint Task : Type*}
    (p : Problem Machine Resource Constraint Task) (order examined : List Machine)
    (relaxed : Bool) (enough : ℕ → Prop) : Prop :=
  examined.IsPrefix order ∧
    if relaxed then
      (examined = order ∨ enough (feasibleCount p examined)) ∧
        ∀ k, k < examined.length → ¬enough (feasibleCount p (order.take k))
    else examined = order

def Preemption {Machine Resource Constraint Task : Type*}
    (p : Problem Machine Resource Constraint Task) (m : Machine)
    (evicted : List Task) : Prop :=
  ∃ ordered : List Task,
    ordered.Perm (evictable p m) ∧
    ordered.Pairwise (fun a b => p.priority a ≤ p.priority b) ∧
    evicted.IsPrefix ordered ∧
    (∀ j, p.demand j ≤ capacityAfter p m evicted j) ∧
    ∀ k, k < evicted.length →
      ¬(∀ j, p.demand j ≤ capacityAfter p m (evicted.take k) j)

/-- **Cluster task placement by feasibility and scoring.** A placement run consists of
an examined machine list and an optional pair of a feasible machine and an eviction list.
For a pending task, `Feasible p m` means every hard constraint holds and, for every resource
`j`, demand is at most free capacity plus the sum of allocations of evictable resident tasks.
A resident task is evictable exactly when `p.canEvict m t` is true and its priority is strictly
lower than the pending task's. Quantities are nonnegative real numbers; priorities are natural
numbers, with larger values denoting higher priority.
The cell and each machine's resident tasks are finite lists without repetitions; the cell
may be empty. `Score` is any linearly ordered type, with larger scores preferred.

The examined list is the entire supplied visitation order in full examination, or its first
prefix satisfying `enough` in relaxed examination, exhausting the cell if no earlier prefix
satisfies it. `enough` is a supplied predicate on the feasible count, false at zero; no
numerical threshold is prescribed. `order` is a permutation of the cell representing a
realized random visitation order; no probability distribution is modeled.

The optional placement is absent exactly when no examined machine is feasible. A selected
machine belongs to the examined list and has score at least that of every feasible examined
machine, allowing ties. The supplied score represents preferences, preemption count and
priority, package locality, spreading across power and failure domains, and packing quality;
no formula or weights are specified. Scores are only compared on feasible examined machines.

The eviction list is the first resource-sufficient prefix of a permutation of the selected
machine's evictable tasks in nondecreasing priority order. Every earlier prefix is
insufficient, so no task is evicted when free capacity already suffices. Optimality is
relative to the examined candidates for this one pending task, with no whole-cell or
joint-placement optimality condition.

Source: A. Verma, L. Pedrosa, M. Korupolu, D. Oppenheimer, E. Tune and J. Wilkes,
"Large-scale cluster management at Google with Borg", EuroSys '15 (2015),
[doi:10.1145/2741948.2741964](https://doi.org/10.1145/2741948.2741964), §3.2
("Scheduling") and §3.4 ("Scalability", "Relaxed randomization");
[open copy](https://research.google.com/pubs/archive/43438.pdf). -/
def_wanted clusterTaskPlacement
    {Machine Resource Constraint Task Score : Type*} [LinearOrder Score]
    (p : Problem Machine Resource Constraint Task)
    (score : {m : Machine // Feasible p m} → Score)
    (order : {ms : List Machine // ms.Perm p.machines})
    (relaxed : Bool) (enough : {e : ℕ → Prop // ¬e 0}) :
    {run : List Machine × Option ({m : Machine // Feasible p m} × List Task) //
      Examination p order.val run.1 relaxed enough.val ∧
      match run.2 with
      | none => ∀ m ∈ run.1, ¬Feasible p m
      | some (m, evicted) =>
          m.val ∈ run.1 ∧
          (∀ (n : Machine), n ∈ run.1 → ∀ hn : Feasible p n,
            score ⟨n, hn⟩ ≤ score m) ∧
          Preemption p m.val evicted}

end ClusterTaskPlacement
