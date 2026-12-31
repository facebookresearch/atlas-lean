/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.LogisticMapFixedPointsAndMultipliers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-step error at the positive logistic fixed point

For `1 < r ≤ 3`, the logistic map `f_r(x) = r x (1 - x)` satisfies
`(f_r(x) - p) / (x - p) = 1 - r x` at the positive fixed point `p = 1 - 1 / r` for all
`x ∈ [0, 1] \ {p}`. On `(0, 1)`, the factor satisfies `|1 - r x| < 1` everywhere when `r ≤ 2`,
and precisely on `(0, 2 / r)` when `2 < r`.
-/

@[expose] public section

namespace MathlibExt.Dynamics.LogisticMapOneStepErrorWanted

open MathlibExt.Dynamics.LogisticMapFixedPointsAndMultipliersWanted

set_option linter.unusedVariables false in
/-- **One-step error at the positive logistic fixed point.** For real $1 < r \le 3$, let
$f_r(x) = rx(1-x)$ and $p = 1 - 1/r$. For every $x \in [0,1]$ with $x \ne p$, the signed
error satisfies $(f_r(x)-p)/(x-p) = 1-rx$. If $r \le 2$, then $|1-rx| < 1$ for every
$x \in (0,1)$. If $2 < r$, then for every $x \in (0,1)$, $|1-rx| < 1$ if and only if
$x < 2/r$, so the part of $(0,1)$ where the factor has absolute value less than one is
$(0,2/r)$.

The hypothesis `hr3 : r ≤ 3` is not used in the proof; it is retained to preserve the source
statement's parameter regime and the frozen API.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*,
AMS Graduate Studies in Mathematics 140, author's preliminary version, §11.1,
equation (11.3), p. 292, and the first paragraph on p. 293][teschl2012ode]. -/
@[nolint unusedArguments]
public theorem one_step_error (r : ℝ) (hr1 : 1 < r) (hr3 : r ≤ 3) :
    let p : ℝ := 1 - 1 / r
    (∀ (x : ℝ), x ∈ Set.Icc 0 1 → x ≠ p →
      (logisticMap r x - p) / (x - p) = 1 - r * x) ∧
    (r ≤ 2 → ∀ (x : ℝ), x ∈ Set.Ioo 0 1 → |1 - r * x| < 1) ∧
    (2 < r → ∀ (x : ℝ), x ∈ Set.Ioo 0 1 → (|1 - r * x| < 1 ↔ x < 2 / r)) := by
  intro p
  have hrpos : 0 < r := by linarith
  have hrne : r ≠ 0 := hrpos.ne'
  refine ⟨?_, ?_, ?_⟩
  · intro x _ hne
    have hsub : x - p ≠ 0 := sub_ne_zero.mpr hne
    rw [div_eq_iff hsub, logisticMap]
    change r * x * (1 - x) - (1 - 1 / r) = (1 - r * x) * (x - (1 - 1 / r))
    field_simp [hrne]
    ring
  · intro hr2 x hx
    rw [abs_lt]
    constructor <;> nlinarith [hx.1, hx.2]
  · intro hr2 x hx
    rw [abs_lt]
    constructor
    · intro h
      have hlt : r * x < 2 := by linarith
      exact (lt_div_iff₀ hrpos).mpr (by linarith)
    · intro hlt
      have hmul : r * x < 2 := by
        have := (lt_div_iff₀ hrpos).mp hlt
        linarith
      exact ⟨by linarith, by nlinarith [hx.1]⟩

end MathlibExt.Dynamics.LogisticMapOneStepErrorWanted
