/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Networking.NetworkCalculusMinPlus

/-! # Arrival and minimum service curves in the extended curve model

Source: Le Boudec and Thiran, <https://leboudec.github.io/netcal/latex/netCalBook.pdf>,
2022 online edition, §1.1.1 and Definitions 1.2.1 and 1.3.1.
-/

@[expose] public section

namespace Cslib.Algorithms.Networking.NetworkCalculus.ExtendedCurve

open scoped NNReal ENNReal

/-- A finite extended curve takes no infinite value. A curve can be finite
at every time without admitting any uniform finite bound.

Source: Le Boudec and Thiran, <https://leboudec.github.io/netcal/latex/netCalBook.pdf>,
2022 online edition, §3.1.3 and Definition 3.1.13. -/
def IsFinite (f : ExtendedCurve) : Prop := ∀ t, f t ≠ ⊤

/-- A cumulative flow is a finite nondecreasing real-time curve with zero
value at time zero. Its negative-time values are zero by `ExtendedCurve`;
no continuity is imposed.

Source: Le Boudec and Thiran, <https://leboudec.github.io/netcal/latex/netCalBook.pdf>,
2022 online edition, §1.1.1 and §1.1.2. -/
def IsCumulative (R : ExtendedCurve) : Prop := R.IsFinite ∧ R 0 = 0

/-- An input and output cumulative flow with no departures ahead of arrivals.
Only the pointwise inequality is needed here; eventual delivery is not
assumed as an additional mathematical premise of the output bound.

Source: Le Boudec and Thiran, <https://leboudec.github.io/netcal/latex/netCalBook.pdf>,
2022 online edition, §1.4 and the proof of Theorem 1.4.3. -/
def IsCumulativePair (R D : ExtendedCurve) : Prop :=
  R.IsCumulative ∧ D.IsCumulative ∧ ∀ t, D t ≤ R t

/-- An arrival curve bounds the increment over every nonnegative time
window. Monotonicity is already carried by `ExtendedCurve`; there is no
requirement that `α(0)` be zero or that the bound be finite. On a cumulative
flow the difference is the ordinary nonnegative increment.

Source: Le Boudec and Thiran, <https://leboudec.github.io/netcal/latex/netCalBook.pdf>,
2022 online edition, Definition 1.2.1. -/
def IsArrivalFor (α R : ExtendedCurve) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → R t - R s ≤ α (t - s)

/-- A minimum service curve starts at zero and its convolution with the
input is a pointwise lower bound on the output. The service curve can
have infinite values at positive durations; the guarantee is not an
assertion that the output equals the convolution.

Source: Le Boudec and Thiran, <https://leboudec.github.io/netcal/latex/netCalBook.pdf>,
2022 online edition, Definition 1.3.1. -/
def IsServiceFor (β R D : ExtendedCurve) : Prop :=
  β 0 = 0 ∧ ∀ t : ℝ, 0 ≤ t → R.conv β t ≤ D t

/-- The zero extension of the pinned finite model is a cumulative flow.

Derived here to compare the finite and extended curve models.

Source: Le Boudec and Thiran, <https://leboudec.github.io/netcal/latex/netCalBook.pdf>,
2022 online edition, §1.1.1. -/
theorem isCumulative_ofNNReal (R : ℝ≥0 → ℝ≥0) (hR : IsCumulativeFlow R) :
    (ofNNReal R hR.1).IsCumulative := by
  refine ⟨?_, ?_⟩
  · intro t
    by_cases h : 0 ≤ t
    · exact (ofNNReal_apply R hR.1 ⟨t, h⟩).trans_ne ENNReal.coe_ne_top
    · change (ofNNReal R hR.1).toOrderHom t ≠ ⊤
      rw [(ofNNReal R hR.1).zero_of_neg (lt_of_not_ge h)]
      exact (ENNReal.coe_ne_top : ((0 : ℝ≥0) : ℝ≥0∞) ≠ ⊤)
  · rw [← NNReal.coe_zero, ofNNReal_apply, hR.2, ENNReal.coe_zero]

/-- The pinned `IsFlowPair` model gives exactly the cumulative and
pointwise no-early-departure hypotheses needed on its zero extensions.

Derived here from the finite-model comparison at nonnegative times.

Source: Le Boudec and Thiran, <https://leboudec.github.io/netcal/latex/netCalBook.pdf>,
2022 online edition, §1.1.2 and §1.4. -/
theorem isCumulativePair_ofNNReal (R D : ℝ≥0 → ℝ≥0) (h : IsFlowPair R D) :
    (ofNNReal R h.1.1).IsCumulativePair (ofNNReal D h.2.1.1) := by
  refine ⟨isCumulative_ofNNReal R h.1, isCumulative_ofNNReal D h.2.1, ?_⟩
  intro t
  by_cases ht : 0 ≤ t
  · let u : ℝ≥0 := ⟨t, ht⟩
    change ofNNReal D h.2.1.1 u ≤ ofNNReal R h.1.1 u
    simpa only [ofNNReal_apply, ENNReal.coe_le_coe] using h.2.2 u
  · change (ofNNReal D h.2.1.1).toOrderHom t ≤ (ofNNReal R h.1.1).toOrderHom t
    rw [(ofNNReal D h.2.1.1).zero_of_neg (lt_of_not_ge ht),
      (ofNNReal R h.1.1).zero_of_neg (lt_of_not_ge ht)]

/-- The extended arrival condition restricts to exactly the pinned finite
arrival condition for zero extensions of monotone finite clocks.

Derived here by coercing the nonnegative window length and increment.

Source: Le Boudec and Thiran, <https://leboudec.github.io/netcal/latex/netCalBook.pdf>,
2022 online edition, Definition 1.2.1. -/
theorem isArrivalFor_ofNNReal_iff (R α : ℝ≥0 → ℝ≥0) (hR : Monotone R) (hα : Monotone α) :
    (ofNNReal α hα).IsArrivalFor (ofNNReal R hR) ↔ IsArrivalCurve R α := by
  constructor
  · intro h
    refine ⟨hα, fun s t hst => ?_⟩
    have h' := h s t s.2 (show (s : ℝ) ≤ t from hst)
    rw [← NNReal.coe_sub hst, ofNNReal_apply, ofNNReal_apply, ofNNReal_apply,
      ← ENNReal.coe_sub, ENNReal.coe_le_coe] at h'
    exact h'
  · rintro ⟨_, h⟩ s t hs hst
    let x : ℝ≥0 := ⟨s, hs⟩
    let y : ℝ≥0 := ⟨t, hs.trans hst⟩
    have hxy : x ≤ y := hst
    change ofNNReal R hR y - ofNNReal R hR x ≤ ofNNReal α hα ((y : ℝ) - (x : ℝ))
    rw [← NNReal.coe_sub hxy, ofNNReal_apply, ofNNReal_apply, ofNNReal_apply,
      ← ENNReal.coe_sub, ENNReal.coe_le_coe]
    exact h x y hxy

/-- The extended service condition restricts to the pinned finite service
condition. The convolution operators agree on zero-extended finite clocks.

Derived here using `conv_ofNNReal`.

Source: Le Boudec and Thiran, <https://leboudec.github.io/netcal/latex/netCalBook.pdf>,
2022 online edition, Definition 1.3.1. -/
theorem isServiceFor_ofNNReal_iff (R D β : ℝ≥0 → ℝ≥0)
    (hR : Monotone R) (hD : Monotone D) (hβ : Monotone β) :
    (ofNNReal β hβ).IsServiceFor (ofNNReal R hR) (ofNNReal D hD) ↔ IsServiceCurve R D β := by
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨hβ, ?_, fun t => ?_⟩
    · simpa only [← NNReal.coe_zero, ofNNReal_apply, ENNReal.coe_eq_zero] using h0
    · simpa only [conv_ofNNReal, ofNNReal_apply] using h t t.2
  · rintro ⟨_, h0, h⟩
    refine ⟨?_, fun t ht => ?_⟩
    · rw [← NNReal.coe_zero, ofNNReal_apply, h0, ENNReal.coe_zero]
    · let u : ℝ≥0 := ⟨t, ht⟩
      change (ofNNReal R hR).conv (ofNNReal β hβ) u ≤ ofNNReal D hD u
      rw [conv_ofNNReal, ofNNReal_apply]
      exact h u

end Cslib.Algorithms.Networking.NetworkCalculus.ExtendedCurve
