/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Analysis.Convex.OnlineGradientDescentSmallLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A capped step for reciprocal, linear and quadratic terms -/

@[expose] public section

namespace MathlibExt.Analysis.Optimization.CappedStepSize

open Real

/-- **Capped step with two optional thresholds.** For real parameters $a,h,b,c$, take the
minimum of $h$, $\sqrt{a/b}$ when $b>0$, and $(a/c)^{1/3}$ when $c>0$. Each inactive
threshold is replaced by the cap, so the step is $h$ if both penalties vanish. For $a<0$
the formula uses the total functions `Real.sqrt` and `Real.rpow`.

Source: [S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich, and A. T. Suresh,
*SCAFFOLD: Stochastic Controlled Averaging for Federated Learning* (ICML 2020.
Open version: Appendix B.2, proof of Lemma 2 (sub-linear convergence rate),
PDF p. 15)][karimireddy2020scaffold] (not read; unverified). -/
noncomputable def step (a h b c : ℝ) : ℝ :=
  min h (min (if 0 < b then √(a / b) else h) (if 0 < c then (a / c) ^ ((1 : ℝ) / 3) else h))

/-- **Capped step-size balance for a three-term bound.** For real $a,h>0$ and $b,c\ge 0$,
let $t$ be the minimum of the cap $h$ and the thresholds $\sqrt{a/b}$ and $(a/c)^{1/3}$,
omitting any threshold with zero denominator. Then $0<t\le h$ and

$$
\frac{a}{t}+bt+ct^2\le \frac{a}{h}+2\sqrt{ab}+2(a^2c)^{1/3}.
$$

The cases with zero coefficients are derived here.

Source: [S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich, and A. T. Suresh,
*SCAFFOLD: Stochastic Controlled Averaging for Federated Learning* (ICML 2020.
Open version: Appendix B.2, proof of Lemma 2 (sub-linear convergence rate),
PDF p. 15)][karimireddy2020scaffold] (not read; unverified). -/
lemma balance {a h b c : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    let t := step a h b c
    0 < t ∧ t ≤ h ∧
      a / t + b * t + c * t ^ 2 ≤ a / h + 2 * √(a * b) + 2 * (a ^ 2 * c) ^ ((1 : ℝ) / 3) := by
  intro t
  let u := if 0 < b then √(a / b) else h
  let v := if 0 < c then (a / c) ^ ((1 : ℝ) / 3) else h
  have hu : 0 < u := by unfold u; split <;> positivity
  have hv : 0 < v := by unfold v; split <;> positivity
  have ht : 0 < t := lt_min hh (lt_min hu hv)
  have hcap := (div_pos ha hh).le
  have lin : b * u = √(a * b) ∧ max (a / h) (a / u) = max (a / h) √(a * b) := by
    rcases hb.eq_or_lt with hb | hb
    · subst b; simp [u, max_eq_left hcap]
    have hu₂ : b * u ^ 2 = a := by
      rw [show u = √(a / b) from ite_eq_left hb, sq_sqrt (by positivity), mul_div_cancel₀ _ hb.ne']
    have e : b * u = √(a * b) := by
      rw [eq_comm, sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← hu₂]
      ring
    refine ⟨e, ?_⟩
    rw [← e, (div_eq_iff_mul_eq hu.ne').mpr (show b * u * u = a by
      rw [mul_assoc, ← pow_two, hu₂])]
  have quad : c * v ^ 2 = (a ^ 2 * c) ^ ((1 : ℝ) / 3) ∧
      max (a / h) (a / v) = max (a / h) ((a ^ 2 * c) ^ ((1 : ℝ) / 3)) := by
    rcases hc.eq_or_lt with hc | hc
    · subst c; simp [v, max_eq_left hcap]
    have cube {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
      simpa [one_div] using Real.rpow_inv_natCast_pow hx (by decide : (3 : ℕ) ≠ 0)
    have hv₃ : c * v ^ 3 = a := by
      rw [show v = (a / c) ^ ((1 : ℝ) / 3) from ite_eq_left hc, cube (by positivity),
        mul_div_cancel₀ _ hc.ne']
    have e : c * v ^ 2 = (a ^ 2 * c) ^ ((1 : ℝ) / 3) := by
      apply (Odd.strictMono_pow (by decide : Odd 3)).injective
      dsimp only
      rw [cube (by positivity), ← hv₃]
      ring
    refine ⟨e, ?_⟩
    rw [← e, (div_eq_iff_mul_eq hv.ne').mpr (show c * v ^ 2 * v = a by
      rw [mul_assoc, ← pow_succ, hv₃])]
  have hmax : a / t = max (a / h) (max √(a * b) ((a ^ 2 * c) ^ ((1 : ℝ) / 3))) := by
    have hanti : AntitoneOn (fun x ↦ a / x) (Set.Ioi 0) :=
      fun _ hx _ _ hxy ↦ div_le_div_of_nonneg_left ha.le hx hxy
    change a / min h (min u v) = _
    rw [hanti.map_min hh (lt_min hu hv), hanti.map_min hu hv, ← max_assoc, lin.2,
      max_right_comm, quad.2, max_right_comm, max_assoc]
  have hlin : b * t ≤ √(a * b) := by
    rw [← lin.1]
    exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hb
  have hquad : c * t ^ 2 ≤ (a ^ 2 * c) ^ ((1 : ℝ) / 3) := by
    rw [← quad.1]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ht.le ((min_le_right _ _).trans (min_le_right _ _)) 2) hc
  have hsum : a / t ≤ a / h + √(a * b) + (a ^ 2 * c) ^ ((1 : ℝ) / 3) := by
    rw [hmax]
    have := sqrt_nonneg (a * b)
    have := Real.rpow_nonneg (show 0 ≤ a ^ 2 * c by positivity) ((1 : ℝ) / 3)
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  exact ⟨ht, min_le_left _ _, by linarith⟩

open MathlibExt.Analysis.Convex.OnlineGradientDescentSmallLoss in
/-- **The capped step for small-loss online gradient descent.** For $H>0$, $D\ge 0$ and
$L\ge 0$, the capped step with $a=D^2$, $h=1/(2H)$, $b=2HL$ and $c=0$ equals the tuned
online gradient step `tunedStep H D L`. This includes the case $L=0$.

Source: derived here. -/
lemma step_eq_tunedStep {H D L : ℝ} (hH : 0 < H) (hD : 0 ≤ D) (hL : 0 ≤ L) :
    step (D ^ 2) (1 / (2 * H)) (2 * H * L) 0 = tunedStep H D L := by
  rcases hL.eq_or_lt with h | h
  · subst L; simp [step, tunedStep]
  have hp : 0 < 2 * H * L := by positivity
  simp [step, tunedStep, h.ne', hp, Real.sqrt_div (sq_nonneg D), Real.sqrt_sq hD, min_comm]

end MathlibExt.Analysis.Optimization.CappedStepSize
