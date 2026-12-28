/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Interval mass of the upper half-plane Poisson kernel

After translation by the center, the interval mass is a difference of arctangents divided by `π`.
An endpoint contributes a limiting angle of `π / 2`, `0`, or `-(π / 2)` according to its position
relative to the center.

## References

* [G. Teschl, *Mathematical Methods in Quantum Mechanics* (2nd ed., §3.4, proof of Theorem 3.23,
  p. 124, after (3.104)–(3.105))][teschl2014mathematical] (not read; unverified).
-/

open Filter Real
open scoped Topology

namespace MathlibExt.Analysis.Complex

-- Compute the limiting angle at a single endpoint, including an endpoint at the center.
private lemma tendsto_endpointAngle (x w : ℝ) :
    Tendsto (fun y ↦ arctan ((x - w) / y)) (𝓝[>] 0)
      (𝓝 (if w < x then π / 2 else if x < w then -(π / 2) else 0)) := by
  rcases lt_trichotomy w x with h | rfl | h
  · simpa only [ite_eq_left h, div_eq_mul_inv, Function.comp_def] using
      (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (tendsto_inv_nhdsGT_zero.const_mul_atTop (sub_pos.mpr h))
  · simp
  · simpa only [ite_eq_right h.not_gt, ite_eq_left h, div_eq_mul_inv, Function.comp_def] using
      (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
        (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (sub_neg.mpr h))

/-- **Interval mass of the Poisson kernel at small height.** Fix real numbers $s<t$ and
$w\in\mathbb R$. The claim attributed to Teschl is that for every height $y>0$ the normalized
mass on $[s,t]$ of the Poisson kernel centered at $w$ is given by the oriented Lebesgue integral

$$
K_y(w) = \frac{1}{\pi}\int_s^t \frac{y}{(x-w)^2+y^2}\,dx
= \frac{1}{\pi}\left(\arctan\frac{t-w}{y}-\arctan\frac{s-w}{y}\right),
$$

and that as $y$ tends to zero from above, $K_y(w)$ tends to $1$ if $w\in(s,t)$, to $1/2$ at
either endpoint, and to $0$ if $w\notin[s,t]$.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics* (2nd ed., §3.4,
proof of Theorem 3.23, p. 124, immediately after
(3.104)–(3.105))][teschl2014mathematical] (not read; unverified). -/
public theorem poissonKernel_intervalMass_eq_and_tendsto {s t : ℝ} (hst : s < t) (w : ℝ) :
    let K : ℝ → ℝ := fun y ↦ π⁻¹ * ∫ x in s..t, y / ((x - w) ^ 2 + y ^ 2)
    (∀ y : ℝ, 0 < y → K y = π⁻¹ * (arctan ((t - w) / y) - arctan ((s - w) / y))) ∧
      Tendsto K (𝓝[>] 0) (𝓝 (if s < w ∧ w < t then 1 else if w = s ∨ w = t then 1 / 2 else 0)) := by
  intro K
  have hK (y : ℝ) : K y = π⁻¹ * (arctan ((t - w) / y) - arctan ((s - w) / y)) := by
    dsimp only [K]
    rw [intervalIntegral.integral_comp_sub_right (fun x ↦ y / (x ^ 2 + y ^ 2)) w]
    congr 1
    simpa only [add_comm (y ^ 2)] using
      (integral_div_sq_add_sq (a := s - w) (b := t - w) (c := y))
  refine ⟨fun y _ ↦ hK y, ?_⟩
  rw [funext hK]
  convert ((tendsto_endpointAngle t w).sub (tendsto_endpointAngle s w)).const_mul π⁻¹ using 2
  split_ifs <;> grind [pi_ne_zero]

end MathlibExt.Analysis.Complex
