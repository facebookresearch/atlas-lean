/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Monotone period function of an equivariant center (Gasull, Problem 16)

Gasull, Some open problems in low dimensional dynamical systems, Problem 16: is the period function
associated with the period annulus of the origin for `ż = i z + (z z̄)ⁿ z^{k+1}`, with `n` and `k`
positive integers, monotonically decreasing?

The original definitions of the field, solutions and least positive return times are
followed by real coordinates for the time evolution. The letter `a` below denotes
a ratio of exponents. The coefficient in the original differential equation is one.
-/

@[expose] public section

namespace MathlibExt.Dynamics.EquivariantCenterPeriodFunctionAMR46Problem0016Wanted

/-!
Source: A. Gasull, Some open problems in low dimensional dynamical systems, SeMA J. 78 (2021),
arXiv:2012.02524, Problem 16. UnsolvedMath record UM-04700016 (`AMR-046-0016`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Solutions are classical solutions `x : ℝ → ℂ` of `ż = F(z)`; `z` has period `T` if a solution
through `z` returns to `z` at time `T > 0` and not before (the minimal period, solutions being
unique). The period annulus is the connected component of the center `0` in the set made of `0` and
the points on periodic orbits, with `0` removed. The orbit of `z₁` is inside that of `z₂` when `z₁`
lies in the component of the complement of the orbit of `z₂` that contains `0`. Monotonically
decreasing is stated strictly (the outer orbit's period is smaller than the inner one's):
Gasull-Rojas reduce the equation to the quadratic reversible center (3) with `D = -k/(2(k + n))` and
show (Proposition 2.1 with Lemma 3.1) that the derivative of its period function has no zeros. Their
Theorem A also gives the limits `2π` at the center and `2(k + n)π/(k + 2n)` at the boundary of the
annulus.
-/

/-- The vector field `F(z) = i z + (z z̄) ^ n z ^ (k + 1)` on `ℂ`. -/
noncomputable def field (n k : ℕ) (z : ℂ) : ℂ :=
  Complex.I * z + (z * starRingEnd ℂ z) ^ n * z ^ (k + 1)

/-- `x` is a solution of `ż = F(z)` defined for all real times. -/
def IsSolution (n k : ℕ) (x : ℝ → ℂ) : Prop :=
  ∀ t, HasDerivAt x (field n k (x t)) t

/-- `z` lies on a periodic orbit of minimal period `T`: a solution through `z` at time `0` returns
to `z` at time `T > 0` and not before. -/
def HasPeriod (n k : ℕ) (z : ℂ) (T : ℝ) : Prop :=
  0 < T ∧ ∃ x, IsSolution n k x ∧ x 0 = z ∧ x T = z ∧ ∀ s ∈ Set.Ioo 0 T, x s ≠ z

/-- The orbit of `z`: the points of the solutions through `z`. -/
def orbit (n k : ℕ) (z : ℂ) : Set ℂ :=
  {w | ∃ x, IsSolution n k x ∧ x 0 = z ∧ ∃ t, x t = w}

/-- The period annulus of the center `0`: the points other than `0` in the connected component of
`0` in the set made of `0` and the points on periodic orbits. -/
noncomputable def periodAnnulus (n k : ℕ) : Set ℂ :=
  connectedComponentIn {z | z = 0 ∨ ∃ T, HasPeriod n k z T} 0 \ {0}

/-- Gasull's question, with a positive answer: for all positive integers `n, k` the period function
of the period annulus of the origin of `ż = i z + (z z̄) ^ n z ^ (k + 1)` is monotonically
decreasing: if the orbit of `z₁` lies inside the orbit of `z₂` (in the component of its complement
containing the center), then the period of `z₂` is smaller than that of `z₁`. -/
def periodFunctionDecreasing : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → ∀ (z₁ z₂ : ℂ) (T₁ T₂ : ℝ), z₁ ∈ periodAnnulus n k →
    z₂ ∈ periodAnnulus n k → z₁ ∈ connectedComponentIn (orbit n k z₂)ᶜ 0 →
      HasPeriod n k z₁ T₁ → HasPeriod n k z₂ T₂ → T₂ < T₁

end MathlibExt.Dynamics.EquivariantCenterPeriodFunctionAMR46Problem0016Wanted

namespace MathlibExt.Dynamics.EquivariantPeriod

/-- Degree of the complex multiplier in the nonlinear part of the equation. -/
def m (n k : ℕ) : ℕ := 2 * n + k

/-- Ratio of the angular frequency multiplier to the exponent governing the level sets. -/
noncomputable def a (n k : ℕ) : ℝ := (k : ℝ) / ((m n k : ℝ) + k)

/-- Nonlinear multiplier in the equation `z' = z (i + W)`. -/
noncomputable def W (n k : ℕ) (z : ℂ) : ℂ := (z * starRingEnd ℂ z) ^ n * z ^ k

/-- The affine function of the imaginary part of `W` whose zero set separates
the component containing the center from the other side of the invariant line. -/
noncomputable def U (n k : ℕ) (z : ℂ) : ℝ := 1 + (W n k z).im / a n k

/-- Amplitude labeling the orbits on the side `U > 0` of the invariant line. -/
noncomputable def A (n k : ℕ) (z : ℂ) : ℝ :=
  ‖z‖ ^ m n k / (a n k * U n k z ^ (1 - a n k))

variable {n k : ℕ}

/-- The ratio of exponents is positive for positive indices. -/
lemma a_pos (hn : 0 < n) (hk : 0 < k) : 0 < a n k := by
  have hm : 0 < m n k := add_pos (mul_pos zero_lt_two hn) hk
  exact div_pos (Nat.cast_pos.mpr hk) (add_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hk))

/-- Positive radial degree makes the ratio of exponents strictly smaller than one half. -/
lemma a_lt_half (hn : 0 < n) (hk : 0 < k) : a n k < 1 / 2 := by
  unfold a m
  push_cast
  rw [div_lt_iff₀ (by positivity)]
  linarith only [show (0 : ℝ) < n from Nat.cast_pos.mpr hn]

/-- The level coordinate is continuous on the entire complex plane. -/
lemma continuous_U (n k : ℕ) : Continuous (U n k) := by
  unfold U W
  fun_prop

/-- The origin has unit level coordinate whenever the angular exponent is positive. -/
lemma U_zero (n : ℕ) (hk : 0 < k) : U n k 0 = 1 := by
  simp [U, W, zero_pow hk.ne']

end MathlibExt.Dynamics.EquivariantPeriod
