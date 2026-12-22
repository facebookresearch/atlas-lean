/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Inequality.TaskBasedEconomy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Linear saving in effective wealth

In the task-based economy with dissipation shocks of Moll, Rachel and Restrepo, a household with
wage $w > 0$ facing the return $r > 0$ has effective wealth $x = a + w/r$. When
$g = (r - \rho)/\sigma < r$, the plan that consumes the share $r - g$ of effective wealth,
$c = (r - g)\,x$, and lets effective wealth grow at the rate $g$ from $x_0 = w/r$, so that
$a_t = (w/r)(e^{g t} - 1)$, satisfies the budget constraint, the natural debt limit, the Euler
equation and the transversality condition of the household problem.

## Main results

* `linear_saving_in_effective_wealth`: in a steady state of the task-based economy with
  dissipation shocks, with $r > \rho$ and $g < r$, the plan of a household of each skill type
  satisfies these conditions.

## Implementation notes

Assets, consumption and effective wealth are those of the module
`Domains.Economics.Inequality.TaskBasedEconomy`: a policy is a pair of functions of the time since
the latest dissipation shock, and effective wealth is `effectiveWealth`. The theorems assume the
plan's assets and consumption only at times $t \ge 0$.

The conditions hold for every wage $w > 0$, return $r > 0$ and $\sigma > 0$ with $g < r$, without
$r > \rho$ (`linearSaving_conditions`). In a steady state these quantities are positive: the
return is, $\sigma$ is a positive parameter, and every wage is (`wage_pos`), since
$r + \delta = \alpha Y/K$ with $r > 0$ and $\delta \ge 0$ makes output positive.

## References

* [B. Moll, L. Rachel and P. Restrepo, *Uneven Growth: Automation's Impact on Income and Wealth
  Inequality* (§2.1, Lemma 1, p. 2653)][moll2022uneven]
-/

@[expose] public section

open Filter Topology WantedExt.Economics.TaskBasedEconomy

namespace Domains.Economics.Inequality.LinearSavingInEffectiveWealth

-- The conditions of the household problem for the linear plan, for every wage `w > 0`, return
-- `r > 0` and `σ > 0` with `g = (r - ρ) / σ < r`: effective wealth is `(w / r) e^{g t}` and grows
-- at the rate `g`, the budget constraint and the natural debt limit hold, consumption is positive
-- and grows at the rate `(r - ρ) / σ`, and `e^{-ρ t} c_t^{-σ} x_t → 0`.
theorem linearSaving_conditions {w r ρ σ g : ℝ} (hw : 0 < w) (hr : 0 < r) (hσ : 0 < σ)
    (hg : g = (r - ρ) / σ) (hgr : g < r) (q : HouseholdPolicy)
    (hassets : ∀ t, 0 ≤ t → q.assets t = w / r * (Real.exp (g * t) - 1))
    (hconsumption : ∀ t, 0 ≤ t → q.consumption t = (r - g) * effectiveWealth w r q t) :
    (∀ t, 0 ≤ t → effectiveWealth w r q t = w / r * Real.exp (g * t)) ∧
    (∀ t, 0 < t → HasDerivAt (effectiveWealth w r q) (g * effectiveWealth w r q t) t) ∧
    (∀ t, 0 < t → HasDerivAt q.assets (w + r * q.assets t - q.consumption t) t) ∧
    (∀ t, 0 ≤ t → -w / r ≤ q.assets t) ∧
    (∀ t, 0 ≤ t → 0 < q.consumption t) ∧
    (∀ t, 0 < t → HasDerivAt q.consumption ((r - ρ) / σ * q.consumption t) t) ∧
    Tendsto (fun t => Real.exp (-ρ * t) * q.consumption t ^ (-σ) * effectiveWealth w r q t)
      atTop (𝓝 0) := by
  have hwr : 0 < w / r := div_pos hw hr
  have hrg : 0 < r - g := sub_pos.mpr hgr
  have hx : ∀ t, 0 ≤ t → effectiveWealth w r q t = w / r * Real.exp (g * t) := by
    intro t ht
    rw [effectiveWealth, hassets t ht]
    ring
  have hc : ∀ t, 0 ≤ t → q.consumption t = (r - g) * (w / r) * Real.exp (g * t) := by
    intro t ht
    rw [hconsumption t ht, hx t ht]
    ring
  -- Near a time `t > 0`, all times are nonnegative, so the closed forms hold there.
  have hnear : ∀ t : ℝ, 0 < t → ∀ᶠ s in 𝓝 t, (0 : ℝ) ≤ s := fun t ht ↦
    (lt_mem_nhds ht).mono fun s hs ↦ hs.le
  -- The derivative of `s ↦ e^{g s}`.
  have hexp : ∀ t, HasDerivAt (fun s ↦ Real.exp (g * s)) (Real.exp (g * t) * g) t := by
    intro t
    simpa using ((hasDerivAt_id t).const_mul g).exp
  refine ⟨hx, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · -- Effective wealth grows at the rate `g`.
    have hd := (hexp t).const_mul (w / r)
    refine (hd.congr_of_eventuallyEq ((hnear t ht).mono fun s hs ↦ hx s hs)).congr_deriv ?_
    rw [hx t ht.le]
    ring
  · -- The budget constraint.
    have hd := ((hexp t).sub_const 1).const_mul (w / r)
    refine (hd.congr_of_eventuallyEq ((hnear t ht).mono fun s hs ↦ hassets s hs)).congr_deriv ?_
    rw [hassets t ht.le, hc t ht.le]
    field_simp
    ring
  · -- The natural debt limit: effective wealth is nonnegative.
    have h : 0 ≤ w / r * Real.exp (g * t) := by positivity
    rw [hassets t ht, neg_div]
    linarith
  · -- Consumption is positive.
    rw [hc t ht]
    exact mul_pos (mul_pos hrg hwr) (Real.exp_pos _)
  · -- The Euler equation: consumption grows at the rate `g = (r - ρ) / σ`.
    have hd := (hexp t).const_mul ((r - g) * (w / r))
    refine (hd.congr_of_eventuallyEq ((hnear t ht).mono fun s hs ↦ hc s hs)).congr_deriv ?_
    rw [hc t ht.le, ← hg]
    ring
  · -- Transversality: the expression is a constant times `e^{(g - r) t}`.
    have hσg : σ * g = r - ρ := by
      rw [hg]
      field_simp
    set K : ℝ := ((r - g) * (w / r)) ^ (-σ) * (w / r) with hK
    have heq : ∀ t, 0 ≤ t → Real.exp (-ρ * t) * q.consumption t ^ (-σ) * effectiveWealth w r q t =
        K * Real.exp ((g - r) * t) := by
      intro t ht
      rw [hc t ht, hx t ht, Real.mul_rpow (mul_pos hrg hwr).le (Real.exp_pos _).le,
        ← Real.exp_mul, hK]
      have he : Real.exp ((g - r) * t) =
          Real.exp (-ρ * t) * Real.exp (g * t * -σ) * Real.exp (g * t) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        linear_combination t * hσg
      rw [he]
      ring
    have hlim : Tendsto (fun t ↦ K * Real.exp ((g - r) * t)) atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hgr))).const_mul K
      simpa using h
    exact hlim.congr' ((eventually_ge_atTop 0).mono fun t ht ↦ (heq t ht).symm)

-- In a steady state of the task-based economy with dissipation shocks, every wage is positive:
-- `r + δ = α Y / K` with `r > 0` and `δ ≥ 0` makes output positive, and
-- `w_z = (1 - α_z) η_z Y / ℓ_z` with `α_z < 1`, `η_z > 0` and `ℓ_z > 0`.
theorem wage_pos {Z : Type*} [Fintype Z] {P : Parameters Z} {S : State Z}
    (hS : S ∈ (taskBasedEconomyWithDissipationShocks Z).1.2 P) (z : Z) : 0 < S.wage z := by
  obtain ⟨hV, hSS⟩ := ((taskBasedEconomyWithDissipationShocks Z).2.2 P S).1 hS
  have hK := hSS.capitalPositive
  have h1 : 0 < capitalShare Z P * output Z P S.capital / S.capital := by
    rw [← hSS.capitalPricing]
    linarith [hSS.interestPositive, hV.depreciationNonnegative]
  have h2 : 0 < capitalShare Z P * output Z P S.capital := by
    have := mul_pos h1 hK
    rwa [div_mul_cancel₀ _ hK.ne'] at this
  have hY : 0 < output Z P S.capital := pos_of_mul_pos_right h2 hV.capitalShareRange.1.le
  rw [hSS.wagePricing z]
  have ha := (hV.automationRange z).2
  exact div_pos (mul_pos (mul_pos (by linarith) (hV.taskWeightPositive z)) hY)
    (hV.populationPositive z)

/-- **Linear saving in effective wealth.** In a steady state of the task-based economy with
dissipation shocks, with return $r$, wages $w_z$, discount rate $\rho$ and inverse elasticity of
intertemporal substitution $\sigma$, let $r > \rho$ and suppose $g = (r - \rho)/\sigma < r$. For a
household of skill type $z$, consider the plan, as a function of the time $t \ge 0$ since the
latest dissipation shock, with assets $a_{z,t} = (w_z/r)(e^{g t} - 1)$ and consumption
$c_{z,t} = (r - g)\,x_{z,t}$, where $x_{z,t} = a_{z,t} + w_z/r$ is effective wealth. Then:

* effective wealth is $x_{z,t} = (w_z/r)\,e^{g t}$, so $x_{z,0} = w_z/r$, and
  $\dot x_{z,t} = g\,x_{z,t}$ for $t > 0$;
* the budget constraint $\dot a_{z,t} = w_z + r a_{z,t} - c_{z,t}$ holds for $t > 0$;
* the natural debt limit $a_{z,t} \ge -w_z/r$ holds for $t \ge 0$;
* consumption is positive and satisfies the Euler equation
  $\dot c_{z,t} = \frac{r - \rho}{\sigma}\,c_{z,t}$ for $t > 0$, that is,
  $\dot c/c = (r - \rho)/\sigma$;
* the transversality condition holds: $e^{-\rho t} c_{z,t}^{-\sigma} x_{z,t} \to 0$ as
  $t \to \infty$.

The general theorem `linearSaving_conditions` drops $r > \rho$: it needs only a positive wage, a
positive return and $\sigma > 0$, with $g < r$.

Source: derived here, for the policy functions (3) of [B. Moll, L. Rachel and P. Restrepo,
*Uneven Growth: Automation's Impact on Income and Wealth Inequality* (§2.1, Lemma 1,
p. 2653)][moll2022uneven], which states that, when $r > (r - \rho)/\sigma$, these policies solve the
household problem. -/
theorem linear_saving_in_effective_wealth {Z : Type*} [Fintype Z] {P : Parameters Z}
    {S : State Z} (hS : S ∈ (taskBasedEconomyWithDissipationShocks Z).1.2 P) (z : Z)
    (hρr : P.discountRate < S.interest) {g : ℝ}
    (hg : g = (S.interest - P.discountRate) / P.riskAversion) (hgr : g < S.interest)
    (q : HouseholdPolicy)
    (hassets : ∀ t, 0 ≤ t → q.assets t = S.wage z / S.interest * (Real.exp (g * t) - 1))
    (hconsumption : ∀ t, 0 ≤ t →
      q.consumption t = (S.interest - g) * effectiveWealth (S.wage z) S.interest q t) :
    (∀ t, 0 ≤ t → effectiveWealth (S.wage z) S.interest q t =
      S.wage z / S.interest * Real.exp (g * t)) ∧
    (∀ t, 0 < t → HasDerivAt (effectiveWealth (S.wage z) S.interest q)
      (g * effectiveWealth (S.wage z) S.interest q t) t) ∧
    (∀ t, 0 < t →
      HasDerivAt q.assets (S.wage z + S.interest * q.assets t - q.consumption t) t) ∧
    (∀ t, 0 ≤ t → -S.wage z / S.interest ≤ q.assets t) ∧
    (∀ t, 0 ≤ t → 0 < q.consumption t) ∧
    (∀ t, 0 < t → HasDerivAt q.consumption
      ((S.interest - P.discountRate) / P.riskAversion * q.consumption t) t) ∧
    Tendsto (fun t => Real.exp (-P.discountRate * t) * q.consumption t ^ (-P.riskAversion) *
      effectiveWealth (S.wage z) S.interest q t) atTop (𝓝 0) := by
  obtain ⟨hV, -⟩ := ((taskBasedEconomyWithDissipationShocks Z).2.2 P S).1 hS
  exact linearSaving_conditions (wage_pos hS z) (hV.discountRatePositive.trans hρr)
    hV.riskAversionPositive hg hgr q hassets hconsumption

end Domains.Economics.Inequality.LinearSavingInEffectiveWealth
