/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import MathlibExt.Analysis.Calculus.StrictSecondDerivativeTest
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Negative tangent direction as a nonminimum witness

## i. Overview

If `g(t) = Pi (x0 + t v)` is upper semicontinuous at `0` and has
`g''(0) < 0`, then `x0` is not a local minimum of `Pi` along the
admissible line: arbitrarily close points on the line have strictly
lower potential.

No assumption on `g'(0)` or on `v` is needed. If `x0` were a minimum
along the line, `0` would be a local minimum of `g`, so `g` would be
lower semicontinuous at `0` (hence continuous there) and `g'(0) = 0`
by Fermat's theorem; and `v = 0` makes `g` constant, so `g''(0) = 0`.
The usual second-order necessary condition, for `g` continuous at `0`
with `g'(0) = 0`, `g''(0) < 0` and `v ≠ 0`, is the special case.

## ii. Key results

- `NonminimumWitness.exists_lower_arbitrarily_close`: lower points
  arbitrarily close.
- `NonminimumWitness.not_forall_le_line`: not a line minimum.

## iii. Table of contents

- A. Nonminimum witness

## iv. References

- Standard second-order necessary conditions for minima in
  variational calculus / optimization (the special case where `g` is
  continuous at `0`, `g'(0) = 0` and `v ≠ 0`).

## A. Nonminimum witness
-/

@[expose] public section

open Filter Topology

namespace NonminimumWitness

/-- Negative second derivative along an admissible line excludes a
local minimum: if `g(t) = Pi (x0 + t v)` is upper semicontinuous at `0`
and `g''(0) < 0`, then arbitrarily close to `x0` along the line there
are admissible points with strictly lower potential.

Neither `g'(0) = 0` nor `v ≠ 0` is assumed: both follow (`g'(0) = 0`
from Fermat's theorem in the contrary case, `v ≠ 0` from `g''(0) < 0`),
and continuity of `g` at `0` is weakened to upper semicontinuity. The
standard statement with `g` continuous at `0`, `g'(0) = 0` and `v ≠ 0`
is the special case; pass `hc.upperSemicontinuousAt` for a continuous
`g`. -/
theorem exists_lower_arbitrarily_close {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Pi : E → ℝ) (x0 v : E)
    (hc : UpperSemicontinuousAt (fun t : ℝ => Pi (x0 + t • v)) 0)
    (hg2 : deriv (deriv (fun t : ℝ => Pi (x0 + t • v))) 0 < 0) :
    ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, t ≠ 0 ∧ |t| * ‖v‖ < ε
      ∧ Pi (x0 + t • v) < Pi x0 := by
  -- for `v = 0` the line function is constant, and `hg2` reads `0 < 0`
  have hv : v ≠ 0 := by
    rintro rfl
    simp at hg2
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  intro ε hε
  by_contra hno
  simp only [not_exists, not_and, not_lt] at hno
  -- otherwise `0` is a local minimum of the line function
  have hmin : IsLocalMin (fun t : ℝ => Pi (x0 + t • v)) 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), Pi (x0 + (0 : ℝ) • v) ≤ Pi (x0 + t • v)
    rw [Metric.eventually_nhds_iff]
    refine ⟨ε / ‖v‖, div_pos hε hvn, fun {t} ht => ?_⟩
    rw [zero_smul, add_zero]
    by_cases ht0 : t = 0
    · subst ht0
      simp
    · refine hno t ht0 ?_
      rw [Real.dist_eq, sub_zero] at ht
      exact (lt_div_iff₀ hvn).mp ht
  -- so the line function is lower semicontinuous, hence continuous, at `0`,
  -- and Fermat's theorem gives `g'(0) = 0`
  have hlsc : LowerSemicontinuousAt (fun t : ℝ => Pi (x0 + t • v)) 0 := by
    intro y hy
    filter_upwards [hmin] with t ht
    exact lt_of_lt_of_le hy ht
  have hcont : ContinuousAt (fun t : ℝ => Pi (x0 + t • v)) 0 :=
    continuousAt_iff_lower_upperSemicontinuousAt.mpr ⟨hlsc, hc⟩
  -- then the second derivative test makes `0` a strict local maximum, a contradiction
  have hmax : IsStrictLocalMax (fun t : ℝ => Pi (x0 + t • v)) 0 :=
    isStrictLocalMax_of_deriv_deriv_neg hg2 hmin.deriv_eq_zero hcont
  have hmin' : ∀ᶠ t in 𝓝[≠] (0 : ℝ), Pi (x0 + (0 : ℝ) • v) ≤ Pi (x0 + t • v) :=
    nhdsWithin_le_nhds hmin
  obtain ⟨t, hlt, hle⟩ := (Filter.Eventually.and hmax hmin').exists
  exact absurd hle (not_le_of_gt hlt)

/-- In particular, `Pi x0` is not a lower bound for `Pi` on the line:
again only upper semicontinuity of `g(t) = Pi (x0 + t v)` at `0` and
`g''(0) < 0` are assumed, and the case with `g` continuous at `0`,
`g'(0) = 0` and `v ≠ 0` is the special case. -/
theorem not_forall_le_line {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Pi : E → ℝ) (x0 v : E)
    (hc : UpperSemicontinuousAt (fun t : ℝ => Pi (x0 + t • v)) 0)
    (hg2 : deriv (deriv (fun t : ℝ => Pi (x0 + t • v))) 0 < 0) :
    ¬ ∀ t : ℝ, Pi (x0 : E) ≤ Pi (x0 + t • v) := by
  intro hall
  obtain ⟨t, -, -, hlt⟩ := exists_lower_arbitrarily_close Pi x0 v hc hg2 1 one_pos
  exact absurd (hall t) (not_le_of_gt hlt)

end NonminimumWitness
