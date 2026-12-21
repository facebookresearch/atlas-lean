/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Queueing.ArrivalDepartureBalance
import Mathlib.Probability.Distributions.Bernoulli

/-! # Sharp finite discrepancy and balance at a path-dependent horizon -/

open ProbabilityTheory ProbabilityTheory.Queueing MeasureTheory Finset Set

-- First go from 1 to 0; then rise forever. All excess arrivals are seen at positive levels,
-- disjoint from the only departure level. Hence the bound is sharp for arbitrarily long paths.
private def ramp : ℕ → ℕ
  | 0 => 1
  | n + 1 => n

private lemma ramp_counts (m : ℕ) :
    queueEpochCounts ramp (m + 2) (Ici 1) = (m, 0) ∧
      queueEpochCounts ramp (m + 2) Set.univ = (m + 1, 1) := by
  classical
  induction m with
  | zero => norm_num [queueEpochCounts, show Finset.range 2 = {0, 1} by decide, ramp,
      filter_insert, filter_singleton]
  | succ m ih =>
    obtain ⟨a, b⟩ := ih
    have step (S : Set ℕ) : queueEpochCounts ramp (m + 2 + 1) S =
        ((queueEpochCounts ramp (m + 2) S).1 + (if m + 1 ∈ S then 1 else 0),
          (queueEpochCounts ramp (m + 2) S).2) := by
      simp [queueEpochCounts, sum_range_succ, ramp]
    rw [step, step, a, b]; simp

example (m : ℕ) :
    let C := queueEpochCounts ramp (m + 2)
    let A : ℝ := (C Set.univ).1
    let D : ℝ := (C Set.univ).2
    |(C (Ici 1)).1 / A - (C (Ici 1)).2 / D| = |A - D| / max A D := by
  dsimp only; rw [(ramp_counts m).1, (ramp_counts m).2]
  push_cast
  rw [max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) m] : (1 : ℝ) ≤ m + 1)]
  simp [abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) / (m + 1))]

-- A fair phase swap gives the same initial and final laws but not the same endpoints
-- on any individual path. One phase observes three jumps and the other observes just one.
private def alternating (b : Bool) (k : ℕ) := (k + b.toNat) % 2
private def horizon (b : Bool) := if b then 1 else 3
private noncomputable abbrev P := bernoulliMeasure false true ⟨1 / 2, by constructor <;> norm_num⟩

example :
    let C := fun b ↦ queueEpochCounts (alternating b) (horizon b) {0}
    (∫ b, ((C b).1 : ℝ) ∂P) = 1 ∧ (∫ b, ((C b).2 : ℝ) ∂P) = 1 := by
  intro C
  have e : IdentDistrib (fun b ↦ alternating b 0) (fun b ↦ alternating b (horizon b)) P P := by
    refine ⟨Measurable.of_discrete.aemeasurable, Measurable.of_discrete.aemeasurable, ?_⟩
    ext s hs
    rw [Measure.map_apply Measurable.of_discrete hs, Measure.map_apply Measurable.of_discrete hs]
    let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    have sym : unitInterval.symm p = p := by ext; norm_num [unitInterval.symm, p]
    change (bernoulliMeasure false true p) _ = (bernoulliMeasure false true p) _
    simp only [bernoulliMeasure, sym, add_apply, smul_apply, Measure.dirac_apply' _ .of_discrete]
    by_cases h₀ : 0 ∈ s <;> by_cases h₁ : 1 ∈ s <;>
      norm_num [Set.indicator, alternating, horizon, h₀, h₁, add_comm]
  have balance := integral_queue_epoch_counts_eq P alternating horizon (ae_of_all _ fun b k ↦ by
    unfold alternating; omega) e 0 (Integrable.of_finite)
  have m : (∫ b, ((C b).1 : ℝ) ∂P) = 1 := by
    rw [integral_bernoulliMeasure]
    norm_num [C, horizon, alternating, queueEpochCounts, show Finset.range 3 = {0, 1, 2} by decide,
      filter_insert, filter_singleton]
  exact ⟨m, balance.2.symm.trans m⟩

open Filter Topology
open scoped NNReal

-- Observe the periodic queue 0,1,2,1,0,... just after the first arrival of each cycle.
-- The two sample sizes never coincide there, but both fractions seeing zero converge to 1/2.
private def cycle (j : ℕ) := if j % 4 = 3 then 1 else j % 4

private lemma cycle_counts (n : ℕ) :
    let C := queueEpochCounts cycle (4 * n + 1)
    C Set.univ = (2 * n + 1, 2 * n) ∧ C {0} = (n + 1, n) := by
  classical
  induction n with
  | zero => norm_num [queueEpochCounts, cycle, Finset.range_one, filter_singleton]
  | succ n ih =>
    obtain ⟨hu, hz⟩ := ih
    have step (S : Set ℕ) : queueEpochCounts cycle (4 * (n + 1) + 1) S =
        let C := queueEpochCounts cycle (4 * n + 1) S
        let inc : ℕ := (if 1 ∈ S then 1 else 0) + (if 0 ∈ S then 1 else 0)
        (C.1 + inc, C.2 + inc) := by
      let m := 4 * n + 1
      have val (j : ℕ) : cycle (m + j) = cycle (1 + j) := by
        unfold cycle; have h : (m + j) % 4 = (1 + j) % 4 := by dsimp [m]; omega
        rw [h]
      have v₁ : cycle m = 1 := val 0
      have v₂ : cycle (m + 1) = 2 := val 1
      have v₃ : cycle (m + 1 + 1) = 1 := val 2
      have v₄ : cycle (m + 1 + 1 + 1) = 0 := val 3
      have v₅ : cycle (m + 1 + 1 + 1 + 1) = 1 := val 4
      rw [show 4 * (n + 1) + 1 = m + 1 + 1 + 1 + 1 by dsimp [m]; omega]
      change queueEpochCounts cycle (m + 1 + 1 + 1 + 1) S =
        ((queueEpochCounts cycle m S).1 + _, (queueEpochCounts cycle m S).2 + _)
      simp only [queueEpochCounts, sum_range_succ, v₁, v₂, v₃, v₄, v₅, Nat.reduceLT,
        true_and, false_and, ite_false, add_zero]
      congr 1 <;> omega
    change queueEpochCounts cycle _ _ = _ ∧ queueEpochCounts cycle _ _ = _
    rw [step, step, hu, hz]; simp; omega

example :
    let C := fun t : ℝ≥0 ↦ queueEpochCounts cycle (4 * ⌊t⌋₊ + 1)
    Tendsto (fun t ↦ ((C t {0}).1 : ℝ) / (C t Set.univ).1) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun t ↦ ((C t {0}).2 : ℝ) / (C t Set.univ).2) atTop (𝓝 (1 / 2)) := by
  intro C
  have jumps (k : ℕ) : cycle (k + 1) = cycle k + 1 ∨ cycle k = cycle (k + 1) + 1 := by
    simp only [cycle]; split_ifs <;> omega
  have natlim : Tendsto (fun t : ℝ≥0 ↦ (⌊t⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  have nonzero := natlim.eventually_gt_atTop 0
  have ratio : Tendsto (fun t : ℝ≥0 ↦ ((C t Set.univ).1 : ℝ) / (C t Set.univ).2) atTop (𝓝 1) := by
    have H := (natlim.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).inv_tendsto_atTop.const_add 1
    rw [add_zero] at H; apply H.congr'; filter_upwards [nonzero] with t ht
    simp only [C, (cycle_counts _).1, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    change 1 + (2 * (⌊t⌋₊ : ℝ))⁻¹ = _; field_simp
  have dep : Tendsto (fun t : ℝ≥0 ↦ ((C t {0}).2 : ℝ) / (C t Set.univ).2) atTop (𝓝 (1 / 2)) := by
    apply tendsto_nhds_of_eventually_eq; filter_upwards [nonzero] with t ht
    simp only [C, (cycle_counts _).2, (cycle_counts _).1, Nat.cast_mul, Nat.cast_ofNat]; field_simp
  have limits := (arrival_departure_queue_length_limits cycle jumps _).2 ratio (fun _ ↦ {0})
  exact ⟨(limits.2 _).mpr dep, dep⟩

-- With unit time between events, the time spent at zero in a four-event cycle is one
-- slot, although one of the two arrivals finds zero and one of the two departures leaves it.
example : queueEpochCounts cycle 4 {0} = (1, 1) ∧ queueEpochCounts cycle 4 Set.univ = (2, 2) ∧
    ((Finset.range 4).filter fun j ↦ cycle j = 0).card = 1 := by
  classical
  norm_num [queueEpochCounts, show range 4 = {0, 1, 2, 3} by decide, cycle,
    filter_insert, filter_singleton]
