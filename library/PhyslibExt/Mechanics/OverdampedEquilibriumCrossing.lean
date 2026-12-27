/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Mechanics.OscillatorResponse
import MathlibExt.Analysis.ODE.ConstantInputRelaxation
import Mathlib.Tactic.Linarith

/-!
# Equilibrium crossings in overdamped free motion

## i. Overview

The damping regime puts the two characteristic roots strictly below zero and separates
them. Dividing the displacement by one exponential reduces a zero to an equation in the
other mode's relative growth factor.

## ii. Key results

* `overdamped_equilibrium_crossing_all_time` bounds the number of zeros on the real line.
* `overdamped_equilibrium_crossing` restricts the zero count to nonnegative times.
  Both statements include the limit at positive infinity.

## iii. Table of contents

* A. The two real modes

## iv. References

* [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
  (v6.12, §2.2.1, Theorem 2.2.1(i), p. 85; §2.4.3, pp. 100–101)][lebl2026diffyqs].
-/

public section

namespace PhyslibExt.Mechanics.OscillatorResponse

open Filter Real Topology
open MathlibExt.Biology.Biophysics.CompartmentKinetics (tendsto_exp_neg_mul)

/-! ## A. The two real modes -/

/-- **Overdamped motion on the whole real line.** Let `m, c, k` be positive reals with
`4 m k < c²`. Set `p = c / (2 m)` and `r₁, r₂ = -p ± √(p² - k/m)`. For real `C₁, C₂` not
both zero, `C₁ exp(r₁ t) + C₂ exp(r₂ t)` has at most one real zero and tends to zero at
positive infinity. The extension of the zero bound from `t ≥ 0` to all real `t` is derived here.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(v6.12, §2.2.1, Theorem 2.2.1(i), p. 85; §2.4.3, pp. 100–101, decay and the zero
equation for nonnegative times)][lebl2026diffyqs]. -/
lemma overdamped_equilibrium_crossing_all_time {m c k C₁ C₂ : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hk : 0 < k) (hover : 4 * m * k < c ^ 2)
    (hC : C₁ ≠ 0 ∨ C₂ ≠ 0) :
    let p := atlasDamping m c
    let r₁ := -p + √(p ^ 2 - k / m)
    let r₂ := -p - √(p ^ 2 - k / m)
    let x := fun t : ℝ ↦ C₁ * exp (r₁ * t) + C₂ * exp (r₂ * t)
    {t : ℝ | x t = 0}.Subsingleton ∧ Tendsto x atTop (𝓝 0) := by
  intro p r₁ r₂ x
  obtain ⟨_, _, _, _, hdisc, hrate⟩ := regime_iff hm hc.le hk
  have hω : √(k / m) < p := hrate.mp (hdisc.mpr hover)
  have hp := (sqrt_nonneg _).trans_lt hω
  have hsplit : 0 < √(p ^ 2 - k / m) := sqrt_pos.2 (sub_pos.mpr (lt_sq_of_sqrt_lt hω))
  have hlt : √(p ^ 2 - k / m) < p := (sqrt_lt' hp).2 (sub_lt_self _ (div_pos hk hm))
  have h₁ : r₁ < 0 := by unfold r₁; linarith only [hlt]
  have h₂ : r₂ < r₁ := by unfold r₁ r₂; linarith only [hsplit]
  constructor
  · have zero_eq (t : ℝ) (ht : x t = 0) : C₂ * exp ((r₂ - r₁) * t) = -C₁ := by
      rw [sub_mul, exp_sub, ← mul_div_assoc, div_eq_iff (exp_ne_zero _), neg_mul]
      unfold x at ht
      linarith only [ht]
    intro s hs t ht
    have hC₂ : C₂ ≠ 0 := by
      rcases hC with h | h
      · intro hz
        exact h (by simpa [hz] using (zero_eq s hs).symm)
      · exact h
    have he := mul_left_cancel₀ hC₂ ((zero_eq s hs).trans (zero_eq t ht).symm)
    exact mul_left_cancel₀ (sub_ne_zero.mpr h₂.ne) (exp_injective he)
  · have hfirst := tendsto_exp_neg_mul (neg_pos.mpr h₁)
    have hsecond := tendsto_exp_neg_mul (neg_pos.mpr (h₂.trans h₁))
    simpa [x] using (hfirst.const_mul C₁).add (hsecond.const_mul C₂)

/-- **Equilibrium in overdamped free motion.** For positive mass `m`, damping coefficient `c`
and stiffness `k` with `4 m k < c²`, put `p = c / (2 m)` and `r₁, r₂ = -p ± √(p² - k/m)`.
If the real coefficients `C₁, C₂` are not both zero, the free displacement
`C₁ exp(r₁ t) + C₂ exp(r₂ t)` vanishes at most once for `t ≥ 0` and converges to zero as
`t` tends to positive infinity.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(v6.12, §2.2.1, Theorem 2.2.1(i), p. 85; §2.4.3, Fig. 2.3 and the zero equation,
pp. 100–101)][lebl2026diffyqs]. -/
theorem overdamped_equilibrium_crossing {m c k C₁ C₂ : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hk : 0 < k) (hover : 4 * m * k < c ^ 2)
    (hC : C₁ ≠ 0 ∨ C₂ ≠ 0) :
    let p := atlasDamping m c
    let r₁ := -p + √(p ^ 2 - k / m)
    let r₂ := -p - √(p ^ 2 - k / m)
    let x := fun t : ℝ ↦ C₁ * exp (r₁ * t) + C₂ * exp (r₂ * t)
    {t : ℝ | 0 ≤ t ∧ x t = 0}.Subsingleton ∧ Tendsto x atTop (𝓝 0) := by
  have h := overdamped_equilibrium_crossing_all_time hm hc hk hover hC
  exact ⟨h.1.anti fun _ ht ↦ ht.2, h.2⟩

end PhyslibExt.Mechanics.OscillatorResponse
