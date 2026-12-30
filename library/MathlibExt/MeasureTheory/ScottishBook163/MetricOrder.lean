/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.CountableJoins
public import MathlibExt.MeasureTheory.ScottishBook163.Submeasure
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Monotone sequences in the metric of an exhaustive submeasure

On a pseudometric Boolean algebra, suppose `φ` tends to zero on pairwise disjoint sequences
and `dist y x = φ (y \ x)` whenever `x ≤ y`. Then every increasing sequence is Cauchy. If the
space is complete and the order has closed graph, countable joins exist; if also `φ x > 0`
for every `x ≠ ⊥`, the Boolean algebra is complete.

## References

* [M. Talagrand, *Maharam's problem* (§7, proof of Theorem 1.2)][talagrand2006maharam]
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MathlibExt.MeasureTheory.BooleanSubmeasure

variable {B : Type*} [BooleanAlgebra B] [PseudoMetricSpace B]

/-- An increasing sequence is Cauchy when its distances are the masses of its increments
and the masses of disjoint sequences tend to zero. -/
theorem cauchySeq_monotone_of_exhaustive (φ : B → ℝ)
    (hexh : ∀ x : ℕ → B, Pairwise (fun i j ↦ Disjoint (x i) (x j)) →
      Tendsto (fun n ↦ φ (x n)) atTop (𝓝 0))
    (hdist : ∀ x y : B, x ≤ y → dist y x = φ (y \ x)) (a : ℕ → B) (ha : Monotone a) :
    CauchySeq a := by
  rw [Metric.cauchySeq_iff']
  by_contra! h
  obtain ⟨ε, hε, he⟩ := h
  choose F hF hεF using he
  let n : ℕ → ℕ := Nat.rec 0 (fun _ p ↦ F p)
  have hn : Monotone n := monotone_nat_of_le_succ (fun i ↦ hF (n i))
  let d (i : ℕ) := a (n (i + 1)) \ a (n i)
  have hdis (i j : ℕ) (hij : i < j) : Disjoint (d i) (d j) :=
    disjoint_sdiff_self_right.mono_left (sdiff_le.trans (ha (hn hij)))
  have hlim := hexh d (fun i j hij ↦ hij.lt_or_gt.elim (hdis i j) (fun h ↦ (hdis j i h).symm))
  apply hε.not_ge (ge_of_tendsto' hlim fun i ↦ ?_)
  change ε ≤ φ (a (F (n i)) \ a (n i))
  rw [← hdist _ _ (ha (hF (n i)))]
  exact hεF (n i)

/-- Metric completeness supplies all countable joins once increasing sequences are Cauchy. -/
theorem countable_joins_of_monotone_cauchy [CompleteSpace B] [OrderClosedTopology B]
    (hc : ∀ a : ℕ → B, Monotone a → CauchySeq a) (S : Set B) (hS : S.Countable) :
    ∃ b, IsLUB S b := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨⊥, isLUB_empty⟩
  obtain ⟨a, rfl⟩ := hS.exists_eq_range hne
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (hc (partialSups a) (partialSups a).monotone)
  have hlub := isLUB_of_tendsto_atTop (partialSups a).monotone hb
  exact ⟨b, by simpa only [IsLUB, upperBounds_range_partialSups] using hlub⟩

/-- Order completeness of a metrically complete Boolean algebra with a strictly positive
exhaustive mass function inducing its distances on comparable pairs. -/
@[instance_reducible]
noncomputable def completeOfMetricExhaustive [CompleteSpace B] [OrderClosedTopology B] (φ : B → ℝ)
    (hpos : ∀ x, x ≠ ⊥ → 0 < φ x)
    (hexh : ∀ x : ℕ → B, Pairwise (fun i j ↦ Disjoint (x i) (x j)) →
      Tendsto (fun n ↦ φ (x n)) atTop (𝓝 0))
    (hdist : ∀ x y : B, x ≤ y → dist y x = φ (y \ x)) : CompleteBooleanAlgebra B :=
  completeOfCountableJoins (countable_of_exhaustive φ hpos hexh)
    (countable_joins_of_monotone_cauchy (cauchySeq_monotone_of_exhaustive φ hexh hdist))

end MathlibExt.MeasureTheory.BooleanSubmeasure
