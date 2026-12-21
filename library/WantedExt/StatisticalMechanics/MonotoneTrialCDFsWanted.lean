/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.CDF

/-! # Monotone trial CDFs and reciprocal-tail entropy -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators unitInterval

namespace WantedExt.StatisticalMechanics

/-- A measurable, nondecreasing function on the unit interval with values in `[0,1]`. -/
def MonotoneTrial : Type :=
  {m : I → ℝ // Measurable m ∧ Monotone m ∧ ∀ t, m t ∈ Icc (0 : ℝ) 1}

/-- Four operations on measurable nondecreasing trial functions `[0,1] → [0,1]`, with their
defining equations.
For uniform interval measure `U`, the real tail is `aₘ(t) = ∫_{[t,1]} m(s) dU(s)`.
The entropy is half the integral over `U` of `(ofReal (aₘ(t)))⁻¹ - (ofReal (1-t))⁻¹`
in the extended nonnegative reals, with truncated subtraction and `0⁻¹ = ∞`; no positive-tail
assumption is made. For any `k+1` sites `qᵢ ∈ [0,1]` and positive real weights `wᵢ` summing
to one, the step trial at `t` is the sum of `wᵢ` over `qᵢ ≤ t`. For any trial function `q`,
the quantile trial at `t ∈ [0,1]` is the real CDF at `t` of the pushforward of `U` by `q`. -/
structure MonotoneTrialCDFEntropyData where
  tail : MonotoneTrial → I → ℝ
  tail_eq (m : MonotoneTrial) (t : I) :
    tail m t = ∫ s in Ici t, m.1 s ∂(volume : Measure I)
  entropy : MonotoneTrial → ENNReal
  entropy_eq (m : MonotoneTrial) :
    entropy m =
      (∫⁻ t : I, (ENNReal.ofReal (tail m t))⁻¹ -
        (ENNReal.ofReal (1 - (t : ℝ)))⁻¹ ∂(volume : Measure I)) / 2
  stepTrial (k : ℕ) (w : Fin (k + 1) → ℝ) (q : Fin (k + 1) → I)
    (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) : MonotoneTrial
  stepTrial_eq (k : ℕ) (w : Fin (k + 1) → ℝ) (q : Fin (k + 1) → I)
    (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) (t : I) :
    (stepTrial k w q hw hsum).1 t = ∑ i, if q i ≤ t then w i else 0
  quantileTrial : MonotoneTrial → MonotoneTrial
  quantileTrial_eq (q : MonotoneTrial) (t : I) :
    (quantileTrial q).1 t =
      ProbabilityTheory.cdf (Measure.map q.1 (volume : Measure I)) (t : ℝ)

/-- Construct the four operations specified by `MonotoneTrialCDFEntropyData`.
For uniform interval measure `U` and a measurable nondecreasing `m : [0,1] → [0,1]`, the real
tail at `t` is `aₘ(t) = ∫_{[t,1]} m(s) dU(s)`. The entropy is half the integral over `U` of
`(ofReal (aₘ(t)))⁻¹ - (ofReal (1-t))⁻¹` in the extended nonnegative reals, with truncated
subtraction and `0⁻¹ = ∞`; this includes the zero trial. For `k+1` sites `qᵢ ∈ [0,1]` and
positive real weights `wᵢ` summing to one, the step trial at `t` is the sum of `wᵢ` over
`qᵢ ≤ t`. For a quantile `q` that is itself a trial function, the associated trial at `t` is
the real CDF at `t` of the pushforward of `U` by `q`.

Comparator pins (formalization provenance only): [SphericalField.lean, lines 19–41][trial],
[lines 241–266][step], [lines 397–410][quantile], and
[PerceptronFreeEnergy.lean, lines 46–62][entropy], at the pinned source revision.

[trial]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SphericalField.lean#L19-L41
[step]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SphericalField.lean#L241-L266
[quantile]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SphericalField.lean#L397-L410
[entropy]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PerceptronFreeEnergy.lean#L46-L62 -/
def_wanted monotoneTrial_cdfs_entropy : MonotoneTrialCDFEntropyData

end WantedExt.StatisticalMechanics
