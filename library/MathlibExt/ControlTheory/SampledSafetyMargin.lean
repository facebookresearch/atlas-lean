/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sampled safety margins over a latency window

A forward error bound for a sampled safety margin gives a strict positivity certificate on a
closed latency window. At equality in the threshold, an affine margin can reach zero at the
right endpoint. The theorem assumes nonnegative bounds for observation error and drift
(with arbitrary real latency).

## References

* Kerianne L. Hobbs, Mark L. Mote, Matthew C.L. Abate, Samuel D. Coogan, and Eric M. Feron,
  *Runtime Assurance for Safety-Critical Systems: An Introduction to Safety Filtering Approaches
  for Complex Control Systems*, IEEE Control Systems Magazine 43(2), 2023, pp. 28–65.
  See “The Simplex Architecture” and “Latched and Unlatched Implementations” for the monitoring
  and switching context (preprint pp. 27–28 and 20–21, respectively, https://arxiv.org/abs/2110.03506).
  The latency bound and its sharpness are derived on the ATLAS page, not stated in the survey.
-/

public section

namespace ControlTheory

/-- **A sampled safety margin with bounded drift certifies safety over a latency window.**
Let the error allowance `ε` and drift bound `v` be nonnegative, and let `τ` be any real. For any
trajectory `x : ℝ → X`, margin `m : X → ℝ`, and estimate `mhat` at time `ts`, suppose
`|m (x t) - mhat| ≤ ε + v * (t - ts)` for all `t ≥ ts`. If `ε + v * τ < mhat`, the margin
is strictly positive at every time in the closed interval `[ts, ts + τ]`, including both endpoints.
No regularity or dynamics of `x` or `m` is required.

The strict threshold is sharp: on the real time line (the trajectory can be the identity),
there exists a margin attaining the absolute error bound for all `t ≥ ts` at estimate `ε + v * τ`
and taking value zero at `ts + τ`.

For the monitoring and switching context, see Hobbs et al., “The Simplex Architecture” and
“Latched and Unlatched Implementations” (https://arxiv.org/abs/2110.03506, pp. 27–28 and 20–21).
The quantitative bound and equality case are derived on the ATLAS page. -/
theorem sampled_safety_margin_latency {X : Type*} {ts ε v τ : ℝ}
    (hε : 0 ≤ ε) (hv : 0 ≤ v) :
    (∀ (x : ℝ → X) (m : X → ℝ) (mhat : ℝ),
      (∀ t ≥ ts, |m (x t) - mhat| ≤ ε + v * (t - ts)) →
        ε + v * τ < mhat → ∀ t ∈ Set.Icc ts (ts + τ), 0 < m (x t)) ∧
    (∃ margin : ℝ → ℝ, (∀ t ≥ ts, |margin t - (ε + v * τ)| = ε + v * (t - ts)) ∧
      margin (ts + τ) = 0) := by
  constructor
  · intro x m mhat herr hmargin t ht
    have htime : t - ts ≤ τ := sub_le_iff_le_add'.2 ht.2
    have hdrift := mul_le_mul_of_nonneg_left htime hv
    have hlower := (abs_le.mp (herr t ht.1)).1
    linarith only [hmargin, hdrift, hlower]
  · refine ⟨fun t ↦ ε + v * τ - ε - v * (t - ts), ?_, ?_⟩
    · intro t ht
      have hbudget : 0 ≤ ε + v * (t - ts) := add_nonneg hε (mul_nonneg hv (sub_nonneg.mpr ht))
      rw [show ε + v * τ - ε - v * (t - ts) - (ε + v * τ) = -(ε + v * (t - ts)) by ring,
        abs_neg, abs_of_nonneg hbudget]
    · ring

end ControlTheory
