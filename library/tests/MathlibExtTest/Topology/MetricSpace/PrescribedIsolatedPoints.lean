/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.PrescribedIsolatedPoints
import Mathlib.Topology.MetricSpace.TransferInstance
import Mathlib.Topology.Instances.Rat
import Mathlib.Data.Rat.Denumerable

/-! # The three metrics in the exercise and boundary cases for prescribed isolated points -/

open Set Metric Topology TopologicalSpace

namespace PrescribedIsolatedPointsTest

-- Lebl I v6.3, §7.1, Exercise 7.1.11(a), p. 263. The usual natural-number metric is unbounded.
example : ∃ d : MetricSpace ℕ, ∀ R : ℝ, ∃ n m : ℕ, R < d.dist n m := by
  refine ⟨inferInstance, fun R ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt R
  exact ⟨m, 0, by simpa [Nat.dist_eq] using hm⟩

private lemma compact_bound {X : Type*} [MetricSpace X] [CompactSpace X] :
    ∃ R : ℝ, ∀ x y : X, dist x y ≤ R := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := X)).isBounded
  exact ⟨R, fun x y ↦ hR (mem_univ x) (mem_univ y)⟩

-- Part (b). A compact metric with 0 as its only non-isolated point is in particular bounded.
example : ∃ d : MetricSpace ℕ, ∃ R : ℝ, ∀ n m : ℕ, d.dist n m ≤ R := by
  have hi := infinite_range_of_injective Nat.succ_injective
  have hp : range Nat.succ ≠ univ := fun h ↦ by
    obtain ⟨n, hn⟩ := eq_univ_iff_forall.mp h 0
    exact Nat.succ_ne_zero n hn
  obtain ⟨d, hc, _⟩ := (exists_compact_metric_isolated_iff (range Nat.succ)).mpr ⟨hi, hp⟩
  exact ⟨d, @compact_bound ℕ d hc⟩

-- Part (c). Pull back rational distance along a bijection. Every point has a different point
-- in every positive-radius ball, not just a subsequence somewhere in the space.
example : ∃ d : MetricSpace ℕ, ∀ n, ∀ ε > 0, ∃ m ≠ n, d.dist m n < ε := by
  obtain ⟨e⟩ := (nonempty_equiv_of_countable : Nonempty (ℕ ≃ ℚ))
  refine ⟨e.metricSpace, fun n ε hε ↦ ?_⟩
  obtain ⟨q, hq, hd⟩ := Metric.mem_closure_iff.mp (dense_compl_singleton (e n) (e n)) ε hε
  obtain ⟨m, rfl⟩ := e.surjective q
  exact ⟨m, fun he ↦ hq (congrArg e he), (dist_comm _ _).trans_lt hd⟩

private abbrev compactWith {X : Type*} (S : Set X) :=
  ∃ d : MetricSpace X, letI := d; CompactSpace X ∧ ∀ n, n ∈ S ↔ IsOpen ({n} : Set X)

private abbrev completeWith {X : Type*} (S : Set X) :=
  ∃ d : MetricSpace X, letI := d; CompleteSpace X ∧ ∀ n, n ∈ S ↔ IsOpen ({n} : Set X)

-- An infinite proper isolated set can have infinite complement as well.
example : compactWith (range (fun n : ℕ ↦ 2 * n)) := by
  apply (exists_compact_metric_isolated_iff _).mpr
  refine ⟨infinite_range_of_injective (fun i j h ↦ by change 2 * i = 2 * j at h; omega), ?_⟩
  intro h
  obtain ⟨n, hn⟩ := eq_univ_iff_forall.mp h 1
  change 2 * n = 1 at hn
  omega

-- The full set of isolated points separates completeness from compactness.
example : completeWith (univ : Set ℕ) ∧ ¬ compactWith (univ : Set ℕ) := by
  exact ⟨(exists_complete_metric_isolated_iff _).mpr infinite_univ,
    fun h ↦ ((exists_compact_metric_isolated_iff _).mp h).2 rfl⟩

-- A metric as in part (c) cannot be complete.
example : ¬ completeWith (∅ : Set ℕ) := fun h ↦ ((exists_complete_metric_isolated_iff _).mp h)
  finite_empty

end PrescribedIsolatedPointsTest
