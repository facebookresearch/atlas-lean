/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The stationary tumor cord at constant cell density

Tosin models a tumor cord around a blood vessel as a saturated mixture of cells, fluid and a rigid
matrix. After rescaling the cord width `w` to `1`, the stationary one-dimensional problem for the
cell volume ratio `φ` and the nutrient `c` is

`−(F φ)'' = w² g(φ) Γ(c)`, `−c'' + α w² φ c = 0` on `(0, 1)`, with `φ' = 0`, `c = 1` at the vessel
`x = 0` and `φ = φ₀`, `c' = 0` at the interface `x = 1`.

This module formalizes two constant-coefficient kernels; they are separate, not one common
constant-density solution of the coupled system:

* `nutrient`: for constant cell density `φ`, the nutrient `c(x) = cosh(k(1 − x))/cosh k` with
  `k = w √(α φ)`, the closed form the source prints as Eq. (43); `nutrient_ode` checks
  `−c'' + k² c = 0` with both derivatives,
  `nutrient_zero` and `nutrient_deriv_one` the boundary conditions, `nutrient_strictAntiOn` the
  monotone decrease, `nutrient_pos_le_one` that `0 < c ≤ 1`, and `one_sub_nutrient_le` the
  depletion bound `1 − c(x) ≤ k²`, which for constant `φ` is the source's
  `‖1 − c‖∞ ≤ α w² ‖φ‖_{L²}`.
* `stress`: for a separately prescribed constant source `w² h`, the generalized stress
  `u(x) = F(φ₀) + w² h (1 − x²)/2`; `stress_ode` checks `−u'' = w² h` with both boundary
  conditions, and `abs_stress_sub_le` the bound `|u − F(φ₀)| ≤ w² |h|/2` on the generalized stress
  (not the source's Theorem 6 bound on `φ − φ₀`). If `φ` is forced to be constant in the coupled
  system, its stress is constant, and `h = 0` for `w > 0`.

The coupled problem with nonconstant `g(φ) Γ(c)`, the Schauder fixed point, the existence and
closeness theorems for general data, and the free-boundary lower bound are not formalized here and
are not stated as theorems.

## References

* A. Tosin, "Multiphase modeling and qualitative analysis of the growth of tumor cords",
  arXiv:0906.5077v1 (2009): Section 5, Eq. (32) (the coupled rescaled problem), Section 5.1,
  Eqs. (34)–(35) (the nutrient and stress subproblems), Proposition 1, Theorem 5, Remark 4 and
  Eqs. (42)–(43) (the constant-density nutrient), and Section 6, Eqs. (53)–(54).
-/

open Real

namespace Domains.Biology.CancerGenomics.TumorCordStationary

/-- The nutrient `c(x) = cosh(k(1 − x))/cosh k` across the cord at constant cell density, with
`k = w √(α φ)`.

Source: A. Tosin, "Multiphase modeling and qualitative analysis of the growth of tumor cords",
arXiv:0906.5077v1 (2009), Section 5, Eq. (42) (the constant-density nutrient problem) and Eq. (43)
(this closed form). -/
noncomputable def nutrient (k x : ℝ) : ℝ := cosh (k * (1 - x)) / cosh k

/-- The nutrient equals `1` at the vessel wall.

Derived here.

Source: A. Tosin, arXiv:0906.5077v1 (2009), Section 5.1, Eq. (34) and Eq. (42) (the boundary
condition `c(0) = 1`). -/
theorem nutrient_zero (k : ℝ) : nutrient k 0 = 1 := by
  unfold nutrient
  rw [sub_zero, mul_one, div_self (cosh_pos k).ne']

/-- The derivative of the nutrient, `c'(x) = −k sinh(k(1 − x))/cosh k`.

Derived here. -/
theorem hasDerivAt_nutrient (k x : ℝ) :
    HasDerivAt (nutrient k) (-(k * sinh (k * (1 - x))) / cosh k) x := by
  have hin : HasDerivAt (fun x : ℝ => k * (1 - x)) (-k) x := by
    have := HasDerivAt.const_mul k (HasDerivAt.const_sub 1 (hasDerivAt_id x))
    simpa using this
  have h := HasDerivAt.div_const (HasDerivAt.comp x (hasDerivAt_cosh (k * (1 - x))) hin) (cosh k)
  refine HasDerivAt.congr_deriv h ?_
  ring

/-- The nutrient has zero flux at the interface: `c'(1) = 0`.

Derived here.

Source: A. Tosin, arXiv:0906.5077v1 (2009), Section 5.1, Eq. (34) and Eq. (42) (the boundary
condition `c'(1) = 0`). -/
theorem nutrient_deriv_one (k : ℝ) : -(k * sinh (k * (1 - 1))) / cosh k = 0 := by
  simp

/-- **The nutrient equation.** The nutrient's derivative has derivative `k² c(x)`, so
`−c'' + k² c = 0`: with `k² = α w² φ` this is the nutrient equation at constant cell density.

Derived here.

Source: A. Tosin, arXiv:0906.5077v1 (2009), Section 5.1, Eq. (34) and Eq. (42) (the nutrient
equation `−∂ₓ²c + α w² φ c = 0`). -/
theorem nutrient_ode (k x : ℝ) :
    HasDerivAt (fun y => -(k * sinh (k * (1 - y))) / cosh k) (k ^ 2 * nutrient k x) x ∧
      -(k ^ 2 * nutrient k x) + k ^ 2 * nutrient k x = 0 := by
  refine ⟨?_, by ring⟩
  have hin : HasDerivAt (fun x : ℝ => k * (1 - x)) (-k) x := by
    have := HasDerivAt.const_mul k (HasDerivAt.const_sub 1 (hasDerivAt_id x))
    simpa using this
  have h := HasDerivAt.div_const (HasDerivAt.neg (HasDerivAt.const_mul k
    (HasDerivAt.comp x (hasDerivAt_sinh (k * (1 - x))) hin))) (cosh k)
  refine HasDerivAt.congr_deriv h ?_
  unfold nutrient
  ring

/-- **The nutrient decreases away from the vessel.** For `k > 0` the nutrient is strictly decreasing
on `[0, 1]`, so its maximum `1` is at the vessel wall.

Derived here.

Source: A. Tosin, arXiv:0906.5077v1 (2009), Proposition 1 (the nutrient is monotonically
decreasing with maximum `1` at the vessel wall). -/
theorem nutrient_strictAntiOn {k : ℝ} (hk : 0 < k) : StrictAntiOn (nutrient k) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  unfold nutrient
  apply div_lt_div_of_pos_right _ (cosh_pos k)
  apply cosh_strictMonoOn
  · exact Set.mem_Ici.mpr (mul_nonneg hk.le (by linarith [hy.2]))
  · exact Set.mem_Ici.mpr (mul_nonneg hk.le (by linarith [hx.2]))
  · nlinarith

/-- The nutrient lies in `(0, 1]` across the cord.

Derived here.

Source: A. Tosin, arXiv:0906.5077v1 (2009), Proposition 1 (the nutrient solution lies in
`U = {0 ≤ c ≤ 1}`). -/
theorem nutrient_pos_le_one (k : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < nutrient k x ∧ nutrient k x ≤ 1 := by
  refine ⟨div_pos (cosh_pos _) (cosh_pos k), ?_⟩
  unfold nutrient
  rw [div_le_one (cosh_pos k), cosh_le_cosh, abs_mul, abs_of_nonneg (by linarith [hx.2] :
    (0 : ℝ) ≤ 1 - x)]
  have : 0 ≤ |k| := abs_nonneg k
  nlinarith [hx.1]

/-- `1 − 1/cosh k ≤ k²`.

Derived here, from `cosh k ≤ exp (k²/2)` and `1 − k² ≤ exp (−k²)`. -/
theorem one_sub_inv_cosh_le (k : ℝ) : 1 - 1 / cosh k ≤ k ^ 2 := by
  have hc := cosh_pos k
  have key : cosh k * (1 - k ^ 2) ≤ 1 := by
    rcases le_or_gt (1 - k ^ 2) 0 with h | h
    · nlinarith
    · have h1 : 1 - k ^ 2 ≤ exp (-k ^ 2) := by linarith [add_one_le_exp (-k ^ 2)]
      have h2 : cosh k ≤ exp (k ^ 2 / 2) := cosh_le_exp_half_sq k
      have h3 : exp (k ^ 2 / 2) * exp (-k ^ 2) = exp (-(k ^ 2 / 2)) := by
        rw [← exp_add]; ring_nf
      have h4 : exp (-(k ^ 2 / 2)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg k])
      calc cosh k * (1 - k ^ 2) ≤ exp (k ^ 2 / 2) * exp (-k ^ 2) :=
            mul_le_mul h2 h1 h.le (exp_pos _).le
        _ ≤ 1 := by rw [h3]; exact h4
  have h1 : 1 ≤ k ^ 2 * cosh k + 1 := by nlinarith [mul_pos hc hc]
  have h2 : (1 - k ^ 2) ≤ 1 / cosh k := by
    rw [le_div_iff₀ hc]; linarith
  linarith

/-- **The depletion bound.** Everywhere, in particular across the cord, `1 − c(x) ≤ k²`; with
`k² = α w² φ` and constant `φ` this is the source's bound `‖1 − c‖∞ ≤ α w² ‖φ‖_{L²}`.

Derived here, in the constant-density case.

Source: A. Tosin, arXiv:0906.5077v1 (2009), Theorem 5 (the estimate
`‖1 − c‖∞ ≤ α w² ‖φ‖_{L²}`). -/
theorem one_sub_nutrient_le (k x : ℝ) : 1 - nutrient k x ≤ k ^ 2 := by
  have h1 : 1 / cosh k ≤ nutrient k x := by
    unfold nutrient
    exact div_le_div_of_nonneg_right (one_le_cosh _) (cosh_pos k).le
  linarith [one_sub_inv_cosh_le k]

/-! ### The stress profile for a constant source -/

/-- The generalized stress `u(x) = F(φ₀) + w² h (1 − x²)/2` for a separately prescribed constant
source `w² h`.

Derived here: the closed-form solution of the stress problem with a constant right-hand side.

Source: A. Tosin, arXiv:0906.5077v1 (2009), Section 5.1, Eq. (35) (the stress problem
`−∂ₓ²F(φ) = w² g Γ`, `∂ₓφ(0) = 0`, `φ(1) = φ₀`), and Remark 4 and Eqs. (53)–(54) (the equivalent
mixed conditions for `F(φ) − F(φ₀)`). -/
noncomputable def stress (F₀ w h x : ℝ) : ℝ := F₀ + w ^ 2 * h * (1 - x ^ 2) / 2

/-- **The stress equation.** `u' = −w² h x` and `u'' = −w² h`, so `−u'' = w² h`; and
`u'(0) = 0`, `u(1) = F(φ₀)`.

Derived here.

Source: A. Tosin, arXiv:0906.5077v1 (2009), Section 5.1, Eq. (35), and Eqs. (53)–(54). -/
theorem stress_ode (F₀ w h x : ℝ) :
    HasDerivAt (stress F₀ w h) (-(w ^ 2 * h * x)) x ∧
      HasDerivAt (fun y => -(w ^ 2 * h * y)) (-(w ^ 2 * h)) x ∧
      -(w ^ 2 * h * 0) = 0 ∧ stress F₀ w h 1 = F₀ := by
  refine ⟨?_, ?_, by ring, by simp [stress]⟩
  · have hd := HasDerivAt.const_add F₀ (HasDerivAt.div_const (HasDerivAt.const_mul (w ^ 2 * h)
      (HasDerivAt.const_sub 1 (HasDerivAt.mul (hasDerivAt_id x) (hasDerivAt_id x)))) 2)
    have e : stress F₀ w h = fun y => F₀ + w ^ 2 * h * (1 - y * y) / 2 := by
      funext y; unfold stress; ring
    rw [e]
    refine HasDerivAt.congr_deriv hd ?_
    simp
    ring
  · have hd := HasDerivAt.neg (HasDerivAt.const_mul (w ^ 2 * h) (hasDerivAt_id x))
    refine HasDerivAt.congr_deriv hd ?_
    simp

/-- **The generalized stress stays near its stress-free value.** Across the cord
`|u(x) − F(φ₀)| ≤ w² |h|/2`, a `w²`-small deviation of the generalized stress. This is a bound on
`F(φ) − F(φ₀)`, not the source's Theorem 6 bound on `φ − φ₀`.

Derived here, for a prescribed constant source.

Source: A. Tosin, arXiv:0906.5077v1 (2009), Section 5.1, Eq. (35), and Eqs. (53)–(54) (the stress
problem whose solution is bounded here). -/
theorem abs_stress_sub_le (F₀ w h : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |stress F₀ w h x - F₀| ≤ w ^ 2 * |h| / 2 := by
  have e : stress F₀ w h x - F₀ = w ^ 2 * h * (1 - x ^ 2) / 2 := by unfold stress; ring
  rw [e, abs_div, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg w),
    abs_of_nonneg (by nlinarith [hx.1, hx.2] : (0 : ℝ) ≤ 1 - x ^ 2), abs_two]
  have hw : 0 ≤ w ^ 2 * |h| := by positivity
  have hx2 : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
  have : w ^ 2 * |h| * (1 - x ^ 2) ≤ w ^ 2 * |h| := by nlinarith [hx.1, hx.2]
  linarith

end Domains.Biology.CancerGenomics.TumorCordStationary
