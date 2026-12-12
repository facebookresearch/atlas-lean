/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Cardinal.CountableCover
import Mathlib.Tactic.Linarith

/-!
# Cardinalities of metric balls about a fixed center

Increasing integer-radius balls exhaust any metric space, but exhaustion does not mean that
one of those balls already has the cardinality of the whole space. The supremum always gives
the right answer, and uncountable cofinality suffices for attainment. Finiteness of every
ball is a different property: it characterizes proper spaces with discrete topology.
-/

public section

open Set Filter Topology Cardinal
open scoped Cardinal

namespace Metric

/-- **Finite balls about one center characterize proper discrete metric spaces.**
Fix $x$ in a metric space $X$. Each open ball of radius $n+1$ about $x$, for $n$ a natural
number, is finite if and only if $X$ is proper (closed balls are compact) and has the discrete
topology.

Source: An infinite metric space with all balls finite is requested in Jiří Lebl,
*Basic Analysis I*, v6.3, §7.2, Exercise 7.2.17(b), p. 273, https://www.jirka.org/ra/.
The fixed-center characterization is derived here. -/
theorem finite_ball_nat_succ_iff_proper_discrete {X : Type*} [MetricSpace X] (x : X) :
    (∀ n : ℕ, (ball x (n + 1 : ℝ)).Finite) ↔ ProperSpace X ∧ DiscreteTopology X := by
  constructor
  · intro h
    have hb (y : X) (r : ℝ) : (closedBall y r).Finite := by
      obtain ⟨n, hn⟩ := exists_nat_gt (r + dist y x)
      apply (h n).subset
      intro z hz
      have ht := dist_triangle z y x
      rw [mem_closedBall] at hz
      rw [mem_ball]
      linarith
    refine ⟨⟨fun y r ↦ (hb y r).isCompact⟩, discreteTopology_iff_isOpen_singleton.mpr ?_⟩
    intro y
    exact isOpen_singleton_of_finite_mem_nhds y (closedBall_mem_nhds y zero_lt_one) (hb y 1)
  · rintro ⟨hp, hd⟩ n
    exact (isCompact_closedBall x (n + 1 : ℝ)).finite_of_discrete.subset ball_subset_closedBall

/-- **Cardinality as a supremum of ball intersections about any fixed center.**
For every subset $S$ of a pseudometric space and any center $x$, the supremum over natural
$n$ of the cardinalities of $S\cap B(x,n+1)$ is $|S|$. The center need not lie in $S$.
The formula applies also when $S$ is empty or finite.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §7.2, Exercise 7.2.17(d), p. 273,
https://www.jirka.org/ra/, poses the existence of an uncountable ball in an uncountable metric
space. The cardinal formula for subsets, and the arbitrary center, are derived here. -/
theorem iSup_mk_inter_ball_nat_succ {X : Type*} [PseudoMetricSpace X] (s : Set X) (x : X) :
    (⨆ n : ℕ, #(s ∩ ball x (n + 1 : ℝ) : Set X)) = #s := by
  have hle (n : ℕ) : #(s ∩ ball x (n + 1 : ℝ) : Set X) ≤ #s :=
    mk_le_mk_of_subset inter_subset_left
  refine le_antisymm (ciSup_le' hle) ?_
  apply Cardinal.mk_subtype_le_of_countable_eventually_mem (l := atTop)
    (f := fun n : ℕ ↦ s ∩ ball x (n + 1 : ℝ))
  · intro y hy
    obtain ⟨N, hN⟩ := exists_nat_gt (dist y x)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨hy, mem_ball.mpr (by linarith)⟩
  · exact le_ciSup ⟨#s, fun _ ⟨n, hn⟩ ↦ hn ▸ hle n⟩

/-- **A ball captures full cardinality at uncountable cofinality.**
Let $S$ be a subset of a pseudometric space. If the cardinal $|S|$ has uncountable cofinality,
then for each center $x$ there is a positive integer radius $n+1$ such that $S\cap B(x,n+1)$
has cardinality $|S|$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §7.2, Exercise 7.2.17(d), p. 273,
https://www.jirka.org/ra/, asks only for an uncountable ball. The assertion about attaining
the full cardinality under a cofinality hypothesis is derived here. -/
theorem exists_mk_inter_ball_eq_of_uncountable_cof {X : Type*} [PseudoMetricSpace X]
    (s : Set X) (x : X) (hc : ℵ₀ < (#s).ord.cof) :
    ∃ n : ℕ, #(s ∩ ball x (n + 1 : ℝ) : Set X) = #s := by
  by_contra! h
  have hlt (n : ℕ) : #(s ∩ ball x (n + 1 : ℝ) : Set X) < #s :=
    lt_of_le_of_ne (mk_le_mk_of_subset inter_subset_left) (h n)
  have hsup := Cardinal.lift_iSup_lt_of_lt_cof_ord (by simpa using hc) hlt
  rw [iSup_mk_inter_ball_nat_succ] at hsup
  exact hsup.false

end Metric
