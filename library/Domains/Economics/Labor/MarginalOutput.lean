/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Labor.TwoLocationPlanning
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Marginal output in the two-location planning problem

An extra match at the high location removes one effective application from the low location.
We differentiate the same hiring formula at both locations, accounting for that change in the
low queue.
-/

public section

namespace Domains.Economics.Labor.TwoLocationPlanning

open MathlibExt.Economics.TwoLocationPlanningWanted

/-- **Marginal output of moving firms between locations.** Let $v > 0$ be the mass of firms
and $g_1 \ge 0$, $g_2 > 0$ the shares of workers sending one and two applications, with
$g_1 + g_2 \le 1$. Write $\mu_1, \mu_2$ for the low and high queues in the two-location
planning problem and $M$ for total hires. At each fraction $0 < r < 1$ of firms at the high
location, $M$ is differentiable and, with $h(t) = 1 - e^{-t} - t e^{-t}$,

$$\frac{1}{v} M'(r) = -h(\mu_1(r)) + h(\mu_2(r))(1 - e^{-\mu_1(r)}).$$

Source: [P. Kircher, *Efficiency of Simultaneous Search*
(§III, (8) and footnote 12)][kircher2009efficiency] (not read; unverified).
The derivative is derived here from the planning formulas. -/
theorem marginalOutput (v g₁ g₂ : ℝ) (hv : 0 < v) (hg₁ : 0 ≤ g₁) (hg₂ : 0 < g₂)
    (hpop : g₁ + g₂ ≤ 1) (r : ℝ) (hr : r ∈ Set.Ioo 0 1) :
    let d := (twoLocationPlanning v g₁ g₂ hv hg₁ hg₂ hpop).1
    DifferentiableAt ℝ d.planOutput r ∧
      (1 / v) * deriv d.planOutput r = -marginalMatch (d.queueLow r) +
        marginalMatch (d.queueHigh r) * (1 - Real.exp (-d.queueLow r)) := by
  -- For a share `s` of firms and a mass `a` of applications, separate the two effects.
  have hires {s a : ℝ → ℝ} {s' a' : ℝ} (hs : HasDerivAt s s' r)
      (ha : HasDerivAt a a' r) (hs₀ : 0 < s r) :
      HasDerivAt (fun x => s x * v * (1 - Real.exp (-(a x / (v * s x)))))
        (s' * v * marginalMatch (a r / (v * s r)) + Real.exp (-(a r / (v * s r))) * a') r := by
    have hq := ha.div (hs.const_mul v) (mul_pos hv hs₀).ne'
    convert (hs.mul_const v).mul (hq.neg.exp.const_sub 1) using 1
    simp only [marginalMatch, Pi.neg_apply, Pi.div_apply]
    field_simp
    ring
  have high := hires (hasDerivAt_id' r) (hasDerivAt_const r g₂) hr.1
  simp only [one_mul, mul_zero, add_zero] at high
  -- The mass reaching the low location is total applications minus high hires.
  let lowMass := fun x => g₁ + g₂ - g₂ * offerProbHigh (g₂ / (v * x))
  have hmass : HasDerivAt lowMass (-(v * marginalMatch (g₂ / (v * r)))) r := by
    apply (high.const_sub (g₁ + g₂)).congr_of_eventuallyEq
    filter_upwards with x
    dsimp [lowMass, offerProbHigh]
    rw [div_div_eq_mul_div]
    field_simp
  have low := hires ((hasDerivAt_id' r).const_sub 1) hmass (sub_pos.mpr hr.2)
  have h := low.add high
  refine ⟨h.differentiableAt, (congrArg (fun y : ℝ => (1 / v) * y) h.deriv).trans ?_⟩
  dsimp only [twoLocationPlanning, planningData, lowMass]
  field_simp
  ring

end Domains.Economics.Labor.TwoLocationPlanning
