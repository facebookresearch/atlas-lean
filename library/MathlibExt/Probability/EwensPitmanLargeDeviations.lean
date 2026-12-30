/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import MathlibExt.Probability.LargeDeviationPrinciple
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith

/-!
# Rate and prefactor for Ewens–Pitman block counts

The candidate rate is good and is finite on the unit interval for discounts in $(0,1)$.
At zero concentration the prefactor is the reciprocal of the discount for every positive
sample size.
-/

@[expose] public noncomputable section

open scoped ENNReal
open MathlibExt.Probability.LargeDeviationPrinciple

namespace ProbabilityTheory.EwensPitman

/-- **Ewens–Pitman cumulant profile.** For real $\alpha,t$, set $L_\alpha(t)=0$ for $t\le 0$
and $L_\alpha(t)=-\log(1-(1-e^{-t})^{1/\alpha})$ for $t>0$. The discount range is
$0<\alpha<1$. Outside it the formula uses real division by zero equal to zero and the real
logarithm of the absolute value, with $\log 0=0$.

Source: [B. Bercu and S. Favaro, *A new look on large deviations and concentration inequalities
for Ewens-Pitman model* (arXiv:2503.06783v1, Theorem 1.1) (not read; unverified)][bercu2026look]. -/
def blockCumulant (α t : ℝ) : ℝ :=
  if 0 < t then -Real.log (1 - (1 - Real.exp (-t)) ^ (1 / α)) else 0

/-- **Ewens–Pitman block rate.** For real $\alpha,x$, take the supremum of
$xt-L_\alpha(t)$ over real $t$, where $L_\alpha$ is the Ewens–Pitman cumulant profile.
Negative terms are clipped to zero, the value at $t=0$. An unbounded supremum is $+\infty$.

Source: [B. Bercu and S. Favaro, *A new look on large deviations and concentration inequalities
for Ewens-Pitman model* (arXiv:2503.06783v1, Theorem 1.1) (not read; unverified)][bercu2026look]. -/
def blockRate (α x : ℝ) : ℝ≥0∞ :=
  ⨆ t : ℝ, ENNReal.ofReal (x * t - blockCumulant α t)

/-- **Goodness of the block rate.** For any real $\alpha$, the Ewens–Pitman block rate is
lower semicontinuous on the real line and has compact finite sublevel sets. -/
theorem isGoodRateFunction_blockRate (α : ℝ) : IsGoodRateFunction (blockRate α) := by
  have hsc : LowerSemicontinuous (blockRate α) := by
    unfold blockRate
    exact lowerSemicontinuous_iSup fun t ↦
      (ENNReal.continuous_ofReal.comp ((continuous_id.mul continuous_const).sub
        continuous_const)).lowerSemicontinuous
  refine ⟨⟨hsc⟩, fun a ↦ ?_⟩
  -- The two slopes ±1 bound every finite sublevel from both sides.
  let b := (ENNReal.ofReal a).toReal
  refine (isCompact_Icc (a := -(b + blockCumulant α (-1)))
    (b := b + blockCumulant α 1)).of_isClosed_subset (hsc.isClosed_preimage _) fun x hx ↦ ?_
  have h (t : ℝ) : x * t - blockCumulant α t ≤ b := by
    apply (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ b from ENNReal.toReal_nonneg)).mp
    rw [show ENNReal.ofReal b = ENNReal.ofReal a from ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]
    exact (le_iSup (fun s ↦ ENNReal.ofReal (x * s - blockCumulant α s)) t).trans hx
  exact ⟨by linarith [h (-1)], by linarith [h 1]⟩

/-- **Bound on the block rate.** For $0<\alpha<1$ and $0\le x\le 1$, the Ewens–Pitman
block rate at $x$ is at most $\log(1/\alpha)$. -/
theorem blockRate_le_log {α x : ℝ} (hα : 0 < α) (hα' : α < 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    blockRate α x ≤ ENNReal.ofReal (Real.log (1 / α)) := by
  have hp : 1 ≤ 1 / α := (one_le_div hα).mpr hα'.le
  refine iSup_le fun t ↦ ENNReal.ofReal_le_ofReal ?_
  unfold blockCumulant
  split_ifs with ht
  · have he := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
    have hpos : 0 < 1 - (1 - Real.exp (-t)) ^ (1 / α) :=
      sub_pos.mpr (Real.rpow_lt_one (sub_nonneg.mpr he.le)
        (sub_lt_self _ (Real.exp_pos _)) (zero_lt_one.trans_le hp))
    -- Bernoulli's inequality controls the small argument of the logarithm.
    have hb := one_add_mul_self_le_rpow_one_add (neg_le_neg he.le) hp
    rw [← sub_eq_add_neg] at hb
    have hlog := Real.log_le_log hpos (show 1 - (1 - Real.exp (-t)) ^ (1 / α) ≤
      1 / α * Real.exp (-t) by linarith)
    rw [Real.log_mul (zero_lt_one.trans_le hp).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    linarith [mul_le_mul_of_nonneg_right hx.2 ht.le]
  · rw [sub_zero]
    exact (mul_nonpos_of_nonneg_of_nonpos hx.1 (le_of_not_gt ht)).trans (Real.log_nonneg hp)

/-- **Ewens–Pitman concentration prefactor.** For real $\alpha,\theta$ and natural $n$, put
$r=\theta/\alpha$. The prefactor is
$P_n\Gamma(n)\Gamma(\theta+1)/(\alpha\Gamma(r+1)\Gamma(n+\theta))$, where
$P_n=(\lfloor r\rfloor+n)^r$ if $\theta>0$ and $P_n=1$ otherwise. The concentration bound
uses $0<\alpha<1$, $\theta\ge 0$ and $n\ge 1$. Division by zero and gamma at its poles give zero.

Source: [B. Bercu and S. Favaro, *A new look on large deviations and concentration inequalities
for Ewens-Pitman model* (arXiv:2503.06783v1, Theorem 1.2) (not read; unverified)][bercu2026look]. -/
def blockPrefactor (α θ : ℝ) (n : ℕ) : ℝ :=
  let r := θ / α
  let P := if 0 < θ then ((⌊r⌋ : ℝ) + n) ^ r else 1
  let c := Real.Gamma n * Real.Gamma (θ + 1) / (Real.Gamma (r + 1) * Real.Gamma (n + θ))
  P * c / α

/-- **Zero concentration.** For any real $\alpha$ and positive integer $n$, the block
prefactor at $\theta=0$ equals $1/\alpha$, with $1/0=0$. -/
theorem blockPrefactor_zero (α : ℝ) {n : ℕ} (hn : 1 ≤ n) : blockPrefactor α 0 n = 1 / α := by
  have h : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  simp [blockPrefactor, Real.Gamma_one, (Real.Gamma_pos_of_pos h).ne']

end ProbabilityTheory.EwensPitman
