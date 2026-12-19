/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.ListSchedulingTicks
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# List scheduling with rounded processing times

Jobs with real processing times are rounded up to whole numbers of ticks of a fixed size, and
the tick counts are list-scheduled on identical machines in any order of the jobs. The makespan
of that schedule, converted back to real time, is at most `2 - 1/m` times the sum of two terms,
for any assignment of the jobs to the machines: the makespan of that assignment, and the tick
size times the largest number of jobs on one of its machines.

## References

* R. L. Graham, *Bounds for Certain Multiprocessing Anomalies*, Bell System Technical Journal
  45(9) (1966), 1563–1581.
-/

namespace Cslib.Algorithms.Lean.Scheduling

open Cslib.Algorithms.Lean

/-- **List scheduling with rounded processing times.** Let a finite list of jobs have real
processing times $p_j \ge 0$, let $\delta > 0$, and let $m \ge 1$ identical machines run without
precedence constraints. Run list scheduling on the tick counts
$\tilde p_j = \lceil p_j / \delta \rceil$, taking the jobs in any order, and let
$\tilde C_{\mathrm{list}}$ be the makespan of the resulting schedule in ticks. For every
assignment $S = (S_1, \dots, S_m)$ of the jobs to the machines, each job occurrence exactly once,
let $C(S) = \max_i \sum_{j \in S_i} p_j$. Then
$$\delta \, \tilde C_{\mathrm{list}} \le \Bigl(2 - \frac{1}{m}\Bigr)
  \Bigl(C(S) + \delta \max_i \lvert S_i \rvert\Bigr).$$

Source: derived here, for the Theorem of §II (p. 1570) of R. L. Graham, *Bounds for Certain
Multiprocessing Anomalies*, Bell System Technical Journal 45(9) (1966), 1563–1581, as posted by
the author (the version read), which is stated there for processing times that are not rounded,
comparing two list schedules. -/
public theorem listSchedule_ticks_le {m : ℕ} [NeZero m] (ps qs : List ℝ) (hqs : qs.Perm ps)
    (hps : ∀ p ∈ ps, 0 ≤ p) {δ : ℝ} (hδ : 0 < δ) (σ : Fin m → List ℝ)
    (hσ : ∑ i, (σ i : Multiset ℝ) = (ps : Multiset ℝ)) :
    δ * (makespan (listSchedule m (qs.map fun p => ⌈p / δ⌉₊)).ret : ℝ) ≤
      (2 - 1 / (m : ℝ)) * (Finset.univ.sup' Finset.univ_nonempty (fun i => (σ i).sum) +
        δ * ((Finset.univ.sup fun i => (σ i).length : ℕ) : ℝ)) := by
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < m := by linarith
  -- The tick counts of `σ` schedule the tick counts of `qs`.
  have hτ : IsScheduleOf (fun i => (σ i).map fun p => ⌈p / δ⌉₊)
      (qs.map fun p => ⌈p / δ⌉₊) := by
    unfold IsScheduleOf
    have h : ∑ i, (((σ i).map fun p => ⌈p / δ⌉₊ : List ℕ) : Multiset ℕ) =
        Multiset.mapAddMonoidHom (fun p : ℝ => ⌈p / δ⌉₊) (∑ i, (σ i : Multiset ℝ)) := by
      rw [map_sum]
      simp [Multiset.mapAddMonoidHom]
    rw [h, hσ, ← Multiset.coe_eq_coe.2 hqs]
    simp [Multiset.mapAddMonoidHom]
  have hσ0 : ∀ i, ∀ p ∈ σ i, 0 ≤ p := by
    intro i p hp
    apply hps
    have hmem : p ∈ ∑ i, (σ i : Multiset ℝ) :=
      Multiset.mem_sum.2 ⟨i, Finset.mem_univ i, by simpa using hp⟩
    rw [hσ] at hmem
    simpa using hmem
  have hgraham := listSchedule_approx (qs.map fun p => ⌈p / δ⌉₊) _ hτ
  have hround := (makespan_rounding_to_ticks_bounds σ hδ hσ0).2
  set L := makespan (listSchedule m (qs.map fun p => ⌈p / δ⌉₊)).ret
  set T := makespan fun i => (σ i).map fun p => ⌈p / δ⌉₊
  set C := Finset.univ.sup' Finset.univ_nonempty fun i => (σ i).sum
  set K := Finset.univ.sup fun i => (σ i).length
  have hgraham' : (m : ℝ) * L ≤ (2 * m - 1) * T := by
    have h := (Nat.cast_le (α := ℝ)).2 hgraham
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * m)] at h
    exact h
  have hcoef : 0 ≤ 2 - 1 / (m : ℝ) := by
    have : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one hm0]; exact hm
    linarith
  calc
    δ * (L : ℝ) = δ / m * (m * L) := by field_simp
    _ ≤ δ / m * ((2 * m - 1) * T) :=
      mul_le_mul_of_nonneg_left hgraham' (div_nonneg hδ.le hm0.le)
    _ = (2 - 1 / (m : ℝ)) * (δ * T) := by field_simp
    _ ≤ (2 - 1 / (m : ℝ)) * (C + δ * K) := mul_le_mul_of_nonneg_left hround hcoef

end Cslib.Algorithms.Lean.Scheduling
