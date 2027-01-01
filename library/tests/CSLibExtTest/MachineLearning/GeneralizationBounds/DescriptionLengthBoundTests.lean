/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.GeneralizationBounds.DescriptionLengthBound

/-!
# Tests for the minimum description length bound with lengths in nats

The two classifiers of a bit, the identity and the negation, described by one bit each: for every
probability law on pairs of bits, $m \ge 1$ and $\delta > 0$, outside an event of outer
probability at most $\delta$, both have $|L_S - L_D| \le \sqrt{(\log 2 + \log(2/\delta))/(2m)}$
and $L_D \le L_S + \sqrt{(1 + \log(2/\delta))/(2m)}$.

Both examples assume $m \ge 1$, $\delta > 0$ and a probability law on pairs of bits; every other
hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.DescriptionLengthBoundTests

open MeasureTheory Real CSLibExt.MachineLearning.GeneralizationBounds MathlibExt.InformationTheory

-- The classifier described by `b`: the identity for `true`, the negation for `false`.
private def flip (b x : Bool) : Bool := if b then x else !x

-- The description of `b` by the one-bit word `[b]` is prefix-free.
private theorem isPrefixFree_singleton : IsPrefixFree fun b : Bool ↦ [b] := by
  intro a b hne hpre
  have := hpre.eq_of_length (by simp)
  simp only [List.cons.injEq, and_true] at this
  exact hne this

/-- The two-sided bound for the two classifiers of a bit. -/
example (D : Measure (Bool × Bool)) [IsProbabilityMeasure D] (m : ℕ) [NeZero m] {δ : ℝ}
    (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m ↦ D) {S | ¬ ∀ b,
      |empiricalRisk (fun b ↦ {p : Bool × Bool | flip b p.1 ≠ p.2}.indicator 1) S b -
        risk (fun b ↦ {p : Bool × Bool | flip b p.1 ≠ p.2}.indicator 1) D b| ≤
        √((log 2 + log (2 / δ)) / (2 * m))} ≤ ENNReal.ofReal δ := by
  have h := abs_empiricalRisk_sub_risk_le_mdl flip (fun _ ↦ (Set.to_countable _).measurableSet)
    isPrefixFree_singleton D m hδ
  simpa using h

/-- The one-sided bound with the length in bits, for the two classifiers of a bit. -/
example (D : Measure (Bool × Bool)) [IsProbabilityMeasure D] (m : ℕ) [NeZero m] {δ : ℝ}
    (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m ↦ D) {S | ¬ ∀ b,
      risk (fun b ↦ {p : Bool × Bool | flip b p.1 ≠ p.2}.indicator 1) D b ≤
        empiricalRisk (fun b ↦ {p : Bool × Bool | flip b p.1 ≠ p.2}.indicator 1) S b +
          √((log 2 + log (2 / δ)) / (2 * m)) ∧
      risk (fun b ↦ {p : Bool × Bool | flip b p.1 ≠ p.2}.indicator 1) D b ≤
        empiricalRisk (fun b ↦ {p : Bool × Bool | flip b p.1 ≠ p.2}.indicator 1) S b +
          √((1 + log (2 / δ)) / (2 * m))} ≤ ENNReal.ofReal δ := by
  have h := risk_le_empiricalRisk_add_mdl flip (fun _ ↦ (Set.to_countable _).measurableSet)
    isPrefixFree_singleton D m hδ
  simpa using h

end CSLibExtTest.MachineLearning.DescriptionLengthBoundTests
