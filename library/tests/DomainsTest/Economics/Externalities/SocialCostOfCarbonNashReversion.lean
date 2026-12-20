/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Externalities.SocialCostOfCarbonNashReversion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Two countries with benefits $6 \log x$ and $12 \log x$ on the positive emissions and marginal
damages $1$ and $2$, whose Nash equilibrium is $(6, 6)$. Playing the Nash equilibrium in every
period is immune to one-period deviations; the emissions $(5, 5)$, below the Nash level, resist
them under Nash reversion when countries are patient; and at the efficient emissions $(2, 4)$,
where the first country is worse off than at the Nash equilibrium, the condition for the first
country fails for every discount factor. -/

open Set MathlibExt.GameTheory MathlibExt.GameTheory.DiscountedRepeatedGame
  MathlibExt.Economics.SocialCostOfCarbon
  Domains.Economics.Externalities.SocialCostOfCarbonNashReversion

namespace DomainsTest.Economics.Externalities.SocialCostOfCarbonNashReversion

/-- Logarithmic benefits `c i * log x`, with `c = (6, 12)`. -/
private noncomputable def benefit (i : Fin 2) (x : ℝ) : ℝ := ![6, 12] i * Real.log x

/-- Marginal damages `1` and `2`. -/
private def damage : Fin 2 → ℝ := ![1, 2]

private theorem deriv_benefit (i : Fin 2) {x : ℝ} (hx : 0 < x) :
    deriv (benefit i) x = ![6, 12] i / x := by
  have h : HasDerivAt (benefit i) (![6, 12] i * x⁻¹) x :=
    (Real.hasDerivAt_log hx.ne').const_mul _
  rw [h.deriv, div_eq_mul_inv]

private theorem differentiableOn_benefit (i : Fin 2) : DifferentiableOn ℝ (benefit i) (Ioi 0) :=
  fun _ hx => ((Real.hasDerivAt_log (ne_of_gt hx)).const_mul _).differentiableAt
    |>.differentiableWithinAt

private theorem strictAntiOn_deriv_benefit (i : Fin 2) :
    StrictAntiOn (deriv (benefit i)) (Ioi 0) := by
  intro x hx y hy hxy
  rw [deriv_benefit i hx, deriv_benefit i hy]
  exact div_lt_div_of_pos_left (by fin_cases i <;> norm_num) hx hxy

/-- The emissions game of the two countries. -/
private noncomputable abbrev G :=
  emissionsGame benefit damage (fun _ => Ioi (0 : ℝ)) fun _ => nonempty_Ioi

/-- A constant profile of positive emissions. -/
private def const (c : ℝ) (hc : 0 < c) : ∀ _ : Fin 2, Ioi (0 : ℝ) := fun _ => ⟨c, hc⟩

private theorem isNash : G.IsNash (const 6 (by norm_num)) := by
  refine ((efficient_and_nash_emissions (B := benefit) (α := damage) (U := fun _ => Ioi 0)
    (fun _ => isOpen_Ioi) (fun _ => convex_Ioi 0) (fun _ => nonempty_Ioi)
    differentiableOn_benefit strictAntiOn_deriv_benefit).2.2.1.1 _).2 fun i => ?_
  rw [deriv_benefit i (by norm_num [const])]
  fin_cases i <;> norm_num [const, damage]

/-- The theorem for the two countries. -/
local notation "reversion" => nashReversion_oneShot (B := benefit) (α := damage)
  (U := fun _ => Ioi 0) (fun _ => isOpen_Ioi) (fun _ => convex_Ioi 0) (fun _ => nonempty_Ioi)
  differentiableOn_benefit strictAntiOn_deriv_benefit isNash

private theorem payoff_const (i : Fin 2) (c : ℝ) (hc : 0 < c) :
    G.payoff i (const c hc) = ![6, 12] i * Real.log c - damage i * (2 * c) := by
  change netBenefit benefit damage i (fun j => (const c hc j : ℝ)) = _
  simp [netBenefit, benefit, const]

-- Playing the Nash equilibrium in every period is immune to one-period deviations.
example : ∀ δ, 0 ≤ δ → δ < 1 → OneShot G δ fun _ => const 6 (by norm_num) :=
  reversion.2.2.2

-- The emissions `(5, 5)`, below the Nash level, give both countries more than the Nash
-- equilibrium, so that patient countries do not gain from one-period deviations from them.
example : ∃ δ₀ < 1, ∀ δ, δ₀ ≤ δ → δ < 1 →
    OneShot G δ (nashReversion (const 5 (by norm_num)) (const 6 (by norm_num))) := by
  refine reversion.2.2.1.1 _ fun i => ?_
  rw [payoff_const, payoff_const]
  have hlog : Real.log 6 - Real.log 5 < 1 / 3 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 / 5 by norm_num)
    linarith
  fin_cases i <;> norm_num [damage] <;> linarith

-- At the efficient emissions `(2, 4)`, the first country's net benefit `6 log 2 - 6` is below its
-- Nash net benefit `6 log 6 - 12`, so that its condition for one-period deviations fails.
example (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let x : ∀ _ : Fin 2, Ioi (0 : ℝ) := fun j => ⟨![2, 4] j, by fin_cases j <;> norm_num⟩
    ¬ (1 - δ) / δ * (G.payoff 0 (Function.update x 0 (const 6 (by norm_num) 0)) - G.payoff 0 x) ≤
      G.payoff 0 x - G.payoff 0 (const 6 (by norm_num)) := by
  intro x hineq
  have hgain := reversion.1 x 0 (x 0)
  rw [Function.update_eq_self] at hgain
  have hfac : 0 ≤ (1 - δ) / δ := div_nonneg (by linarith) hδ0.le
  have hx : G.payoff 0 x = 6 * Real.log 2 - 6 := by
    change netBenefit benefit damage 0 (fun j => (x j : ℝ)) = _
    simp [netBenefit, benefit, damage, x, Fin.sum_univ_two]
    norm_num
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hx, payoff_const] at hineq
  norm_num [damage] at hineq
  nlinarith [mul_nonneg hfac (sub_nonneg.2 hgain)]

end DomainsTest.Economics.Externalities.SocialCostOfCarbonNashReversion
