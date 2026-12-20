/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Privacy.Basic

/-!
# Differential privacy as a hockey-stick divergence bound

Let `Ω` be a countable type whose singletons are measurable, so that every subset of `Ω` is an
event. Values are in `ℝ≥0∞`, where subtraction is truncated: `a - b = 0` when `a ≤ b`, so for
finite values `a - b` is the positive part `max (a - b) 0`. For measures `P, Q` on `Ω` and a
factor `γ ∈ [0, ∞]`:

* `measure_sub_mul_measure_le_tsum`: the excess `P S - γ Q S` of every event `S` is at most the
  sum `∑' r, (P {r} - γ Q {r})` of the pointwise excesses;
* `iSup_measure_sub_mul_measure_eq_tsum`: the supremum of these excesses over all events is that
  sum. For probability measures and `γ ≥ 1` this common value is the *hockey-stick divergence*
  `E_γ(P ‖ Q)`;
* `measure_sub_mul_measure_setOf_lt_eq_tsum`: when `Q` is a finite measure and `γ < ∞`, the
  supremum is attained at the event `{r | γ Q {r} < P {r}}`.

Reading `DifferentiallyPrivate` through this identity, for a relation `Adj` on `X`, a map
`M : X → Measure Ω`, a real `ε` and `δ ∈ [0, ∞]`:

* `differentiallyPrivate_iff_tsum_sub_le`: `M` is `(ε, δ)`-differentially private for `Adj` if
  and only if `∑' r, (M x {r} - e^ε M y {r}) ≤ δ` for all `x, y` with `Adj x y`;
* `differentiallyPrivate_zero_iff_measure_singleton_le`: `M` is `(ε, 0)`-differentially private
  for `Adj` if and only if `M x {r} ≤ e^ε M y {r}` for all `x, y` with `Adj x y` and every `r`;
* `hockeyStick_characterization`: the identity for probability measures and a real `γ ≥ 1`,
  with the two characterizations for a mechanism whose values are probability measures.

Dwork and Roth, *The Algorithmic Foundations of Differential Privacy*, 2014, state
`(ε, δ)`-differential privacy as a bound on the approximate max divergence (Remark 3.2 with
Definition 3.6), and the proof of their Lemma 3.17 uses the excess set and the identity on it.
Ghosh, Roughgarden and Sundararajan, *Universally Utility-Maximizing Privacy Mechanisms*,
SIAM J. Comput. 41 (2012), Section 2.1, define differential privacy of a mechanism with a countable
range by the pointwise bound, for a symmetric neighbouring relation; their first footnote notes
that this agrees with the bound on events.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Cslib.Crypto.Privacy

variable {X Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]

-- The excess of an event is at most the sum of the pointwise excesses.
theorem measure_sub_mul_measure_le_tsum (P Q : Measure Ω) (γ : ℝ≥0∞) (S : Set Ω) :
    P S - γ * Q S ≤ ∑' r, (P {r} - γ * Q {r}) := by
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  rw [tsub_le_iff_right, ← Measure.tsum_indicator_apply_singleton P S hS,
    ← Measure.tsum_indicator_apply_singleton Q S hS, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun r ↦ ?_
  by_cases hr : r ∈ S
  · simpa [Set.indicator_of_mem hr] using le_tsub_add
  · simp [Set.indicator_of_notMem hr]

-- The supremum of the excesses of events is the sum of the pointwise excesses: a finite partial
-- sum equals its part over the outcomes where `P` exceeds `γ Q`, which is the excess of that finite
-- event.
theorem iSup_measure_sub_mul_measure_eq_tsum (P Q : Measure Ω) (γ : ℝ≥0∞) :
    ⨆ S : Set Ω, (P S - γ * Q S) = ∑' r, (P {r} - γ * Q {r}) := by
  classical
  refine le_antisymm (iSup_le (measure_sub_mul_measure_le_tsum P Q γ)) ?_
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  set F' := F.filter fun r ↦ γ * Q {r} < P {r}
  have hsum : ∑ r ∈ F', (P {r} - γ * Q {r}) = ∑ r ∈ F, (P {r} - γ * Q {r}) :=
    Finset.sum_filter_of_ne fun r _ hr ↦ tsub_pos_iff_lt.mp (pos_iff_ne_zero.mpr hr)
  have hfin : ∑ r ∈ F', γ * Q {r} ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun r hr ↦ ((Finset.mem_filter.mp hr).2.trans_le le_top).ne
  have hadd : ∑ r ∈ F', (P {r} - γ * Q {r}) + ∑ r ∈ F', γ * Q {r} = ∑ r ∈ F', P {r} := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r hr ↦ tsub_add_cancel_of_le (Finset.mem_filter.mp hr).2.le
  calc ∑ r ∈ F, (P {r} - γ * Q {r})
      = ∑ r ∈ F', P {r} - ∑ r ∈ F', γ * Q {r} := by
        rw [← hsum, ← hadd, ENNReal.add_sub_cancel_right hfin]
    _ = P F' - γ * Q F' := by rw [← Finset.mul_sum, sum_measure_singleton, sum_measure_singleton]
    _ ≤ ⨆ S : Set Ω, (P S - γ * Q S) := le_iSup (fun S : Set Ω ↦ P S - γ * Q S) (F' : Set Ω)

-- When `γ Q` is finite, the supremum of the excesses is attained at the set of outcomes where `P`
-- exceeds `γ Q`.
theorem measure_sub_mul_measure_setOf_lt_eq_tsum (P Q : Measure Ω) [IsFiniteMeasure Q]
    {γ : ℝ≥0∞} (hγ : γ ≠ ∞) :
    P {r | γ * Q {r} < P {r}} - γ * Q {r | γ * Q {r} < P {r}} = ∑' r, (P {r} - γ * Q {r}) := by
  set A := {r | γ * Q {r} < P {r}}
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  have hfin : γ * Q A ≠ ∞ := ENNReal.mul_ne_top hγ (measure_ne_top Q A)
  have hadd : ∑' r, (P {r} - γ * Q {r}) + γ * Q A = P A := by
    rw [← Measure.tsum_indicator_apply_singleton P A hA,
      ← Measure.tsum_indicator_apply_singleton Q A hA, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_congr fun r ↦ ?_
    by_cases hr : γ * Q {r} < P {r}
    · simp [Set.indicator_of_mem (show r ∈ A from hr), tsub_add_cancel_of_le hr.le]
    · simp [Set.indicator_of_notMem (show r ∉ A from hr), tsub_eq_zero_of_le (not_lt.mp hr)]
  rw [← hadd, ENNReal.add_sub_cancel_right hfin]

-- On a countable space, `(ε, δ)`-differential privacy is the bound `δ` on the sum of the
-- pointwise excesses of `M x` over `e^ε M y`, for every neighbouring pair `x, y`.
theorem differentiallyPrivate_iff_tsum_sub_le {Adj : X → X → Prop} {M : X → Measure Ω} {ε : ℝ}
    {δ : ℝ≥0∞} :
    DifferentiallyPrivate Adj M ε δ ↔
      ∀ ⦃x y : X⦄, Adj x y → ∑' r, (M x {r} - ENNReal.ofReal (Real.exp ε) * M y {r}) ≤ δ := by
  unfold DifferentiallyPrivate
  refine forall₂_congr fun x y ↦ imp_congr_right fun _ ↦ ?_
  rw [← iSup_measure_sub_mul_measure_eq_tsum, iSup_le_iff]
  exact ⟨fun h S ↦ tsub_le_iff_left.mpr (h S MeasurableSet.of_discrete),
    fun h S _ ↦ tsub_le_iff_left.mp (h S)⟩

-- Pure differential privacy on a countable space is the pointwise likelihood-ratio bound.
theorem differentiallyPrivate_zero_iff_measure_singleton_le {Adj : X → X → Prop}
    {M : X → Measure Ω} {ε : ℝ} :
    DifferentiallyPrivate Adj M ε 0 ↔
      ∀ ⦃x y : X⦄, Adj x y → ∀ r, M x {r} ≤ ENNReal.ofReal (Real.exp ε) * M y {r} := by
  simp only [differentiallyPrivate_iff_tsum_sub_le, nonpos_iff_eq_zero, tsum_eq_zero_iff,
    tsub_eq_zero_iff_le]

/-- **Differential privacy as a hockey-stick divergence bound.** Let `Ω` be a countable type whose
singletons are measurable, so that every subset of `Ω` is an event. Values are in `ℝ≥0∞`, where
`a - b` is truncated subtraction, the positive part `max (a - b) 0` for finite values.

* For probability measures `P, Q` on `Ω` and a real `γ ≥ 1`, the hockey-stick divergence
  `E_γ(P ‖ Q) = ⨆ S, (P S - γ Q S)`, the supremum over all subsets `S` of `Ω`, equals
  `∑' r, (P {r} - γ Q {r})`, the sum over the outcomes `r` of the positive parts of
  `P {r} - γ Q {r}`. Truncating the differences `P S - γ Q S` at `0` does not change their
  supremum, which is at least `0`, their value at `S = ∅`.
* Let `Adj` be a relation on a type `X`, `M : X → Measure Ω` a mechanism whose values are
  probability measures, `ε` real and `δ ∈ [0, ∞]`. Then `M` is `(ε, δ)`-differentially private for
  `Adj` if and only if `∑' r, (M x {r} - e^ε M y {r}) ≤ δ` for all `x, y` with `Adj x y`; for
  `ε ≥ 0`, so that `e^ε ≥ 1`, the sum is `E_{e^ε}(M x ‖ M y)`.
* In particular `M` is `(ε, 0)`-differentially private for `Adj` if and only if
  `M x {r} ≤ e^ε M y {r}` for all `x, y` with `Adj x y` and every outcome `r`.

Source: Dwork and Roth, *The Algorithmic Foundations of Differential Privacy*, 2014, Definition
2.4 with Definition 2.2 (randomized algorithms with a discrete range), Remark 3.2 with Definition
3.6 (approximate max divergence), and the proof of Lemma 3.17 (the set of outcomes whose
probability under the first law exceeds `e^ε` times their probability under the second); Ghosh,
Roughgarden and Sundararajan, *Universally Utility-Maximizing Privacy Mechanisms*, SIAM J. Comput.
41 (2012), Section 2.1 and its first footnote (the pointwise ratio bound for a countable range,
equivalent there to the bound on events). -/
theorem hockeyStick_characterization :
    (∀ (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (γ : ℝ), 1 ≤ γ →
        ⨆ S : Set Ω, (P S - ENNReal.ofReal γ * Q S) = ∑' r, (P {r} - ENNReal.ofReal γ * Q {r})) ∧
      ∀ {X : Type*} (Adj : X → X → Prop) (M : X → Measure Ω) [∀ x, IsProbabilityMeasure (M x)]
        (ε : ℝ),
        (∀ δ : ℝ≥0∞, DifferentiallyPrivate Adj M ε δ ↔
          ∀ ⦃x y : X⦄, Adj x y → ∑' r, (M x {r} - ENNReal.ofReal (Real.exp ε) * M y {r}) ≤ δ) ∧
        (DifferentiallyPrivate Adj M ε 0 ↔
          ∀ ⦃x y : X⦄, Adj x y → ∀ r, M x {r} ≤ ENNReal.ofReal (Real.exp ε) * M y {r}) :=
  ⟨fun P Q _ _ γ _ ↦ iSup_measure_sub_mul_measure_eq_tsum P Q (ENNReal.ofReal γ),
    fun _ _ _ _ ↦ ⟨fun _ ↦ differentiallyPrivate_iff_tsum_sub_le,
      differentiallyPrivate_zero_iff_measure_singleton_le⟩⟩

end Cslib.Crypto.Privacy
