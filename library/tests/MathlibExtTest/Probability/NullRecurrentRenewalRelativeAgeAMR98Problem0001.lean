/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.NullRecurrentRenewalRelativeAgeAMR98Problem0001
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for relative age in null recurrent renewal processes

These examples check the renewal epochs and the interval inequalities of `relativeAgeLE` on unit
recurrence times (the cycle `[2, 3)` covers `t = 5/2` with relative age exactly `1/2`), that
`relativeAgeLE` is an event for measurable increments, that the non-lattice hypothesis excludes
constant recurrence times, and they derive the explicit failing process from
`nullRecurrentRelativeAgeUniform_refuted`.

Source: H. Thorisson, Some Open Probability Problems, Problem 1.1; J. Angus and Y. Ding, On the
ratio of current age to total life for null recurrent renewal processes, Statist. Probab. Lett.
(2020), https://www.sciencedirect.com/science/article/pii/S0167715220300481.
-/

namespace MathlibExtTest.Probability.NullRecurrentRenewalRelativeAgeAMR98Problem0001

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Probability.NullRecurrentRenewalRelativeAgeAMR98Problem0001Wanted

/-- The renewal epochs start at `0`. -/
example {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) : renewalEpoch X 0 ω = 0 := by
  simp [renewalEpoch]

/-- Each renewal epoch adds the next recurrence time. -/
example {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    renewalEpoch X (n + 1) ω = renewalEpoch X n ω + X n ω := by
  simp [renewalEpoch, Finset.sum_range_succ]

/-- With unit recurrence times the cycle `[2, 3)` covers `t = 5/2`, whose relative age `1/2`
satisfies the inequality `t - S n ≤ u * X n` at `u = 1/2` (an endpoint case). -/
example : relativeAgeLE (fun _ (_ : Unit) => (1 : ℝ)) (5 / 2) (1 / 2) = Set.univ := by
  ext ω
  simp only [Set.mem_univ, iff_true]
  refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num [renewalEpoch, Finset.sum_range_succ]

/-- With unit recurrence times no cycle covers `t = 5/2` with relative age at most `1/4`: the only
covering cycle is `[2, 3)`. -/
example : relativeAgeLE (fun _ (_ : Unit) => (1 : ℝ)) (5 / 2) (1 / 4) = ∅ := by
  ext ω
  simp only [relativeAgeLE, renewalEpoch, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro n h1 h2 h3
  push_cast at h2
  have hn3 : n < 3 := by exact_mod_cast (show (n : ℝ) < 3 by linarith)
  have hn1 : 1 < n := by exact_mod_cast (show (1 : ℝ) < n by linarith)
  obtain rfl : n = 2 := by omega
  norm_num at h3

/-- For measurable increments, `relativeAgeLE X t u` is an event: a countable union over the
covering cycle of measurable conditions. -/
example {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (t u : ℝ) :
    MeasurableSet (relativeAgeLE X t u) := by
  have hS : ∀ n, Measurable fun ω => renewalEpoch X n ω := fun n => by
    simp only [renewalEpoch]
    exact Finset.measurable_sum _ fun i _ => hX i
  simp only [relativeAgeLE, Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun n =>
    (measurableSet_le (hS n) measurable_const).inter
      ((measurableSet_lt measurable_const (hS (n + 1))).inter
        (measurableSet_le (measurable_const.sub (hS n)) (measurable_const.mul (hX n))))

/-- Constant recurrence times are lattice: at `d = 1` the lattice event has probability `1`, so
the non-lattice hypothesis of `nullRecurrentRelativeAgeUniform` excludes them. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    ¬ P {ω | ∃ k : ℤ, (fun _ (_ : Ω) => (1 : ℝ)) 0 ω = k * 1} < 1 := by
  have h : {ω : Ω | ∃ k : ℤ, (fun _ (_ : Ω) => (1 : ℝ)) 0 ω = k * 1} = Set.univ :=
    Set.eq_univ_of_forall fun _ => ⟨1, by norm_num⟩
  rw [h, measure_univ]
  exact lt_irrefl 1

/-- The refutation gives an explicit null recurrent renewal process (i.i.d. strictly positive
non-lattice recurrence times of infinite mean) and a `u ∈ [0, 1]` at which `P(U_t ≤ u)` does not
tend to `u`. -/
example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (X : ℕ → Ω → ℝ), (∀ i, Measurable (X i)) ∧ iIndepFun X P ∧
    (∀ i, IdentDistrib (X i) (X 0) P P) ∧ (∀ i ω, 0 < X i ω) ∧
    (∀ d : ℝ, 0 < d → P {ω | ∃ k : ℤ, X 0 ω = k * d} < 1) ∧
    ∫⁻ ω, ENNReal.ofReal (X 0 ω) ∂P = ⊤ ∧
    ∃ u ∈ Set.Icc (0 : ℝ) 1,
      ¬ Tendsto (fun t : ℝ => P (relativeAgeLE X t u)) atTop (𝓝 (ENNReal.ofReal u)) := by
  by_contra hcon
  apply nullRecurrentRelativeAgeUniform_refuted
  intro Ω _ P _ X hm hi hd hp hl hinf u hu
  by_contra hu'
  exact hcon ⟨Ω, inferInstance, P, inferInstance, X, hm, hi, hd, hp, hl, hinf, u, hu, hu'⟩

end MathlibExtTest.Probability.NullRecurrentRenewalRelativeAgeAMR98Problem0001
