/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Lower bounds for nonpreemptive two-machine open shop

Each original job needs one whole operation on each specified machine. There is no
prescribed order between its operations. The makespan is bounded below by either machine
load and by the sum of the two operation lengths of every individual job.
-/

@[expose] public section

namespace Cslib.Scheduling.TwoMachineOpenShop

open Finset
variable {n : ℕ}

/-- **Start times for both operations of each job.** Each operation stays on its
specified machine and runs to completion, with no splitting or migration.

Source: classical open-shop model of T. Gonzalez and S. Sahni, *Open shop scheduling to minimize
finish time*, J. ACM 23 (1976), 665–679 (not read; unverified); see also H. Lu, Y. Yuan, X. Liu,
X. Han and Y. Zhou, *An FPTAS for Two-Machine Open-Shop Scheduling with a Single Unavailability
Interval*, arXiv:2609.11693v1 (2026), [§1, p. 2](https://arxiv.org/pdf/2609.11693v1#page=2). -/
structure Plan (n : ℕ) where
  /-- **First-machine start indexed by original job.**

Source: H. Lu, Y. Yuan, X. Liu, X. Han and Y. Zhou, *An FPTAS for Two-Machine Open-Shop
Scheduling with a Single Unavailability Interval*, arXiv:2609.11693v1 (2026), [§1, p.
2](https://arxiv.org/pdf/2609.11693v1#page=2). -/
  left : Fin n → ℕ
  /-- **Second-machine start indexed by original job.**

Source: H. Lu, Y. Yuan, X. Liu, X. Han and Y. Zhou, *An FPTAS for Two-Machine Open-Shop
Scheduling with a Single Unavailability Interval*, arXiv:2609.11693v1 (2026), [§1, p.
2](https://arxiv.org/pdf/2609.11693v1#page=2). -/
  right : Fin n → ℕ

/-- **Two operations do not overlap.** Positive operations use half-open intervals.
An operation of length zero occupies no time even if its start lies inside another interval.

Source: ordinary nonpreemptive open-shop constraints in H. Lu, Y. Yuan, X. Liu, X. Han and Y.
Zhou, *An FPTAS for Two-Machine Open-Shop Scheduling with a Single Unavailability Interval*,
arXiv:2609.11693v1 (2026), [§1, p. 2](https://arxiv.org/pdf/2609.11693v1#page=2). -/
def Apart (s p t q : ℕ) := p = 0 ∨ q = 0 ∨ s+p ≤ t ∨ t+q ≤ s

/-- **Half-open interval semantics.** Disjointness of the actual integer-time intervals
is equivalent to the numerical nonoverlap condition, also when either duration is zero.

Source: verification for the classical setting in H. Lu, Y. Yuan, X. Liu, X. Han and Y. Zhou,
*An FPTAS for Two-Machine Open-Shop Scheduling with a Single Unavailability Interval*,
arXiv:2609.11693v1 (2026), [§1](https://arxiv.org/pdf/2609.11693v1#page=2). -/
theorem apart_iff (s p t q : ℕ) : Apart s p t q ↔ Disjoint (Set.Ico s (s+p)) (Set.Ico t (t+q)) := by
  rw [Set.disjoint_left]; simp only [Set.mem_Ico]; unfold Apart; constructor
  · rintro (h | h | h | h) x hx hy <;> omega
  · intro dis; by_contra! bad
    exact dis (a := max s t) ⟨le_max_left ..,by omega⟩ ⟨le_max_right ..,by omega⟩

/-- **A legal open-shop schedule by a deadline.** Both machine rows are nonoverlapping,
so are the two operations of each job, and all of their completion times are bounded.
Neither a common permutation nor a uniform machine order is part of feasibility.

Source: T. Gonzalez and S. Sahni, *Open shop scheduling to minimize finish time*, J. ACM 23
(1976), 665–679 (not read; unverified); model as described in H. Lu, Y. Yuan, X. Liu, X. Han and
Y. Zhou, *An FPTAS for Two-Machine Open-Shop Scheduling with a Single Unavailability Interval*,
arXiv:2609.11693v1 (2026), [§1, p. 2](https://arxiv.org/pdf/2609.11693v1#page=2). -/
def Fits (a b : Fin n → ℕ) (S : Plan n) (T : ℕ) :=
  (∀ i j, i ≠ j → Apart (S.left i) (a i) (S.left j) (a j)) ∧
  (∀ i j, i ≠ j → Apart (S.right i) (b i) (S.right j) (b j)) ∧
  (∀ i, Apart (S.left i) (a i) (S.right i) (b i)) ∧
  ∀ i, S.left i + a i ≤ T ∧ S.right i + b i ≤ T

/-- **Sharp horizon candidate.** Take the largest of the two machine loads and all
individual jobs' combined durations, with the empty instance assigned zero.

Source: T. Gonzalez and S. Sahni, *Open shop scheduling to minimize finish time*, J. ACM 23
(1976), 665–679 (not read; unverified), the classical two-machine makespan result referenced by
H. Lu, Y. Yuan, X. Liu, X. Han and Y. Zhou, *An FPTAS for Two-Machine Open-Shop Scheduling with
a Single Unavailability Interval*, arXiv:2609.11693v1 (2026), [§1, p.
2](https://arxiv.org/pdf/2609.11693v1#page=2); the bounds are proved here. -/
def horizon (a b : Fin n → ℕ) := max (max (∑ i, a i) (∑ i, b i)) (univ.sup (fun i => a i + b i))

/-- **Exactly when the load and job bounds fit.**

Source: derived here for the open shop of Gonzalez and Sahni; see H. Lu, Y. Yuan, X. Liu, X. Han
and Y. Zhou, *An FPTAS for Two-Machine Open-Shop Scheduling with a Single Unavailability
Interval*, arXiv:2609.11693v1 (2026), [§1](https://arxiv.org/pdf/2609.11693v1#page=2).
Reference: T. Gonzalez and S. Sahni, *Open shop scheduling to minimize finish time*, J. ACM 23
(1976), 665–679 (not read; unverified). -/
theorem horizon_le (a b : Fin n → ℕ) (T : ℕ) : horizon a b ≤ T ↔
    (∑ i, a i) ≤ T ∧ (∑ i, b i) ≤ T ∧ ∀ i, a i + b i ≤ T := by simp [horizon]

private theorem lane_capacity (start dur : Fin n → ℕ) (T : ℕ)
    (stop : ∀ i, start i + dur i ≤ T)
    (sep : ∀ i j, i ≠ j → Apart (start i) (dur i) (start j) (dur j)) :
    (∑ i, dur i) ≤ T := by
  let busy (i : Fin n) (u : ℕ) := start i ≤ u ∧ u < start i + dur i
  let : ∀ i u, Decidable (busy i u) := fun i u =>
    inferInstanceAs (Decidable (start i ≤ u ∧ u < start i + dur i))
  have len (i : Fin n) : ∑ u ∈ range T, (if busy i u then 1 else 0) = dur i := by
    classical
    have f : (range T).filter (fun u => busy i u) = Ico (start i) (start i+dur i) := by
      ext u; simp only [mem_filter,mem_range,mem_Ico,busy]; have := stop i; omega
    rw [Finset.sum_boole,f,Nat.card_Ico]; simp
  have unit (u : ℕ) : ∑ i : Fin n, (if busy i u then 1 else 0) ≤ 1 := by
    rw [Finset.sum_boole]; apply card_le_one.mpr
    intro i mi j mj; by_contra ne; obtain ⟨ai,bi⟩ := (mem_filter.mp mi).2
    obtain ⟨aj,bj⟩ := (mem_filter.mp mj).2; have := sep i j ne; unfold Apart at this; omega
  calc
    _ = ∑ i : Fin n, ∑ u ∈ range T, (if busy i u then 1 else 0) :=
      sum_congr rfl (fun i _ => (len i).symm)
    _ = ∑ u ∈ range T, ∑ i : Fin n, (if busy i u then 1 else 0) := sum_comm
    _ ≤ ∑ _u ∈ range T, 1 := sum_le_sum (fun u _ => unit u)
    _ = T := by simp

/-- **Lower bound for every schedule.** Each busy time slot is used at most once on a
machine. Each job's positive intervals are disjoint on the two machines, giving the
third bound. No structural assumption on the competitor's schedule is needed.

Source: independent lower-bound proof here for the classical problem in H. Lu, Y. Yuan, X. Liu,
X. Han and Y. Zhou, *An FPTAS for Two-Machine Open-Shop Scheduling with a Single Unavailability
Interval*, arXiv:2609.11693v1 (2026), [§1](https://arxiv.org/pdf/2609.11693v1#page=2). -/
theorem lower_bound {a b : Fin n → ℕ} {S T} (valid : Fits a b S T) : horizon a b ≤ T := by
  apply (horizon_le ..).mpr; obtain ⟨l,r,j,stop⟩ := valid
  refine ⟨lane_capacity _ _ _ (fun i => (stop i).1) l,
    lane_capacity _ _ _ (fun i => (stop i).2) r,?_⟩
  intro i; obtain ⟨u,v⟩ := stop i; rcases j i with h | h | h | h <;> omega

end Cslib.Scheduling.TwoMachineOpenShop
