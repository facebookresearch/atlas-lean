/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.StatisticalIndistinguishability
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Tests for statistical indistinguishability of distribution ensembles

Point masses at identical strings have zero gap; at distinct strings a singleton and its
complement give opposite gaps of magnitude one. We test lengths that grow with the index,
and a pair of ensembles that disagree only at index zero.
-/

namespace Cslib.Crypto.FrameworkTests

open MeasureTheory Cslib.Crypto.Framework MathlibExt.Probability.TotalVariationDistance

private noncomputable def point (w : List Bool) : PMF (List Bool) := PMF.pure w

private def w₀ (n : ℕ) : List Bool := List.replicate n false

private def w₁ (n : ℕ) : List Bool := true :: w₀ n

private theorem w₀_ne_w₁ (n : ℕ) : w₀ n ≠ w₁ n := by
  intro h
  have hl := congrArg List.length h
  simp [w₁] at hl

-- These event calculations need no measurable-space structure.
private theorem singleton_gap (n : ℕ) :
    ((point (w₀ n)).toOuterMeasure {w₀ n}).toReal -
      ((point (w₁ n)).toOuterMeasure {w₀ n}).toReal = 1 := by
  classical
  simp [point, PMF.toOuterMeasure_pure_apply, Ne.symm (w₀_ne_w₁ n)]

example (n : ℕ) :
    ((point (w₀ n)).toOuterMeasure ({w₀ n} : Set (List Bool))ᶜ).toReal -
      ((point (w₁ n)).toOuterMeasure ({w₀ n} : Set (List Bool))ᶜ).toReal = -1 := by
  classical
  simp [point, PMF.toOuterMeasure_pure_apply, Ne.symm (w₀_ne_w₁ n)]

-- A singleton separates the strings at every index, so every uniform bound is at least one.
example : ¬ StatisticallyIndistinguishable (fun n => point (w₀ n)) (fun n => point (w₁ n)) := by
  intro h
  obtain ⟨e, he, hE⟩ := statisticallyIndistinguishable_iff_exists_rat_bound.mp h
  apply not_negligibleAdv_const (δ := 1) one_pos
  refine (negligibleAdv_ratCast_iff.mpr he).mono fun n => ?_
  linarith only [hE n {w₀ n}, singleton_gap n]

private noncomputable def spikeLaw (n : ℕ) : PMF (List Bool) :=
  if n = 0 then point (w₁ n) else point (w₀ n)

-- The error can be one at zero, but zero is a uniform bound from index one onward.
private theorem spike_indistinguishable :
    StatisticallyIndistinguishable (fun n => point (w₀ n)) spikeLaw := by
  classical
  have he : NegligibleAdv (fun n : ℕ => ((if n = 0 then 1 else 0 : ℚ) : ℝ)) := by
    refine NegligibleAdv.of_eventually_le fun c => ⟨1, fun n hn => ?_⟩
    simp only [ite_eq_right (Nat.ne_of_gt hn), Rat.cast_zero]
    positivity
  refine statisticallyIndistinguishable_iff_exists_rat_bound.mpr
    ⟨fun n => if n = 0 then 1 else 0, negligibleAdv_ratCast_iff.mp he, fun n E => ?_⟩
  by_cases hn : n = 0
  · subst n
    by_cases h₀ : w₀ 0 ∈ E <;> by_cases h₁ : w₁ 0 ∈ E <;>
      norm_num [spikeLaw, point, PMF.toOuterMeasure_pure_apply, h₀, h₁]
  · simp [spikeLaw, hn]

section TotalVariation

-- The event tests above do not need this instance; only the TV clients do.
local instance : MeasurableSpace (List Bool) := ⊤

-- The independently computed TV endpoints do not use the ensemble equivalence.
private theorem same_tv (n : ℕ) :
    totalVariationDist (point (w₀ n)).toMeasure (point (w₀ n)).toMeasure = 0 :=
  totalVariationDist_self

private theorem distinct_tv (n : ℕ) :
    totalVariationDist (point (w₀ n)).toMeasure (point (w₁ n)).toMeasure = 1 := by
  simp only [point, PMF.toMeasure_pure]
  simp [totalVariationDist_dirac, w₀_ne_w₁ n]

example (n : ℕ) :
    totalVariationDist (point (w₀ n)).toMeasure (spikeLaw n).toMeasure =
      if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · simpa [spikeLaw, hn] using distinct_tv 0
  · simpa [spikeLaw, hn] using same_tv n

-- Client uses of both directions, including a pair that is not pointwise equal.
example : StatisticallyIndistinguishable (fun n => point (w₀ n)) (fun n => point (w₀ n)) := by
  apply statisticallyIndistinguishable_iff_negligibleAdv_totalVariationDist.mpr
  simpa only [same_tv] using negligibleAdv_zero

example : NegligibleAdv (fun n =>
    totalVariationDist (point (w₀ n)).toMeasure (spikeLaw n).toMeasure) :=
  statisticallyIndistinguishable_iff_negligibleAdv_totalVariationDist.mp spike_indistinguishable

end TotalVariation

end Cslib.Crypto.FrameworkTests
