/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Demography.HomeostaticCloneSize.GPA
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Critical clone size given survival

`SurvivingClone.scaleLaw` gives the finite-time conditional law and the exponential limit
for the number of stem cells descended from one labelled founder.
-/

@[expose] public section

open Filter MathlibExt.Probability.LinearBirthDeath
open Domains.Biology.Demography.HomeostaticCloneSize
open scoped Topology

namespace SurvivingClone

/-- Kendall's mass at `n` divided by the probability of survival from one founder, for equal
birth and death rates `a` and time `t`. For `a, t ≥ 0` this gives the conditional mass at
**positive** sizes. At `n = 0` it is the extinction-to-survival ratio, not a conditional mass.
The formula uses real division, including division by zero with value zero. -/
noncomputable def mass (a t : ℝ) (n : ℕ) := prob a a t n / (1 - prob a a t 0)

/-- **Survival and exponential scaling of a critical clone.** Start with one labelled stem
cell. For `r > 0` and division rate `l > 0`, use the linear birth–death law with both rates
`a = r * l`. In the division model, `r` is the probability of each symmetric outcome.
The result for the birth–death law needs only positivity of the two factors.

At every `t ≥ 0`, survival has probability `1 / (1 + a*t)`. Given survival, the mass at
`j + 1` for `j ≥ 0` is `(a*t / (1 + a*t))^j / (1 + a*t)` and the mean is `1 + a*t`.
At time zero all mass is at one. For `t > 0` the conditional probability that the size
divided by `a*t` strictly exceeds `x ≥ 0` sums the masses starting at `⌊a*t*x⌋₊ + 1`.
This probability tends to `exp (-x)` as real time tends to infinity.

Source: K. B. Athreya and P. E. Ney, *Branching Processes*, Springer (1972),
Ch. III, §5 (not read; unverified).

Source: A. M. Klein and B. D. Simons, *Universal patterns of stem cell fate in cycling adult
tissues*, Development 138 (2011), 3103–3111, Box 2 (not read; unverified).

The strict-tail limit is derived here from the one-founder conditional mass. -/
theorem scaleLaw (r l : ℝ) :
    0 < r → 0 < l → let a := r * l
    (∀ t ≥ 0, 1 - prob a a t 0 = 1 / (1 + a * t) ∧
      (∀ j : ℕ, mass a t (j + 1) = (1 / (1 + a * t)) * (a * t / (1 + a * t)) ^ j) ∧
      HasSum (fun j : ℕ => (j + 1 : ℝ) * mass a t (j + 1)) (1 + a * t)) ∧
    ∀ x ≥ 0, Tendsto (fun t : ℝ => ∑' j : ℕ, mass a t (⌊a * t * x⌋₊ + j + 1)) atTop
      (𝓝 (Real.exp (-x))) := by
  intro hr hl a
  have ha : 0 < a := mul_pos hr hl
  have atom (t : ℝ) (ht : 0 ≤ t) (j : ℕ) :
      mass a t (j + 1) = (1 / (1 + a * t)) * (a * t / (1 + a * t)) ^ j := by
    simpa only [mass, transitionProb_one_left, div_mul_eq_mul_div, one_mul] using
      critical_conditional_mass a t ha.le ht j
  constructor
  · intro t ht
    refine ⟨?_, atom t ht, ?_⟩
    · rw [← transitionProb_one_left, transitionProb_one_zero_balanced,
        one_sub_div (show 1 + a * t ≠ 0 by positivity), add_sub_cancel_right]
    · have h := hasSum_mul_transitionProb_div ha.le ha.le ht 1
      rw [critical_conditionedSize a t ha.le ht] at h
      simpa only [mass, transitionProb_one_left, Nat.cast_add, Nat.cast_one, mul_div_assoc] using h
  intro x hx
  -- Shifting the normalized positive-size series by k multiplies every term by q^k.
  have tail (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
      HasSum (fun j : ℕ => mass a t (k + j + 1)) ((a * t / (1 + a * t)) ^ k) := by
    have hp : 0 < 1 - prob a a t 0 := one_sub_extinctionProb_pos ha.le ha.le ht
    have hsum : HasSum (fun j : ℕ => mass a t (j + 1)) 1 := by
      simpa only [mass, transitionProb_one_left, div_self hp.ne'] using
        (hasSum_transitionProb_succ ha.le ha.le ht 1).div_const (1 - prob a a t 0)
    have h := hsum.mul_left ((a * t / (1 + a * t)) ^ k)
    rw [mul_one] at h
    refine h.congr_fun fun j => ?_
    rw [atom t ht, atom t ht, pow_add, mul_left_comm]
  -- At y = a*t the negative log tail is (⌊x*y⌋₊ / y) * (y * log (1 + 1/y)).
  have h := ((tendsto_nat_floor_mul_div_atTop hx).mul
    (Real.tendsto_mul_log_one_add_div_atTop 1)).neg
  rw [mul_one] at h
  have hy : Tendsto (fun t : ℝ => a * t) atTop atTop := tendsto_id.const_mul_atTop ha
  apply (((Real.continuous_exp.tendsto _).comp h).comp hy).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hat := mul_pos ha ht
  change Real.exp (-((⌊x * (a * t)⌋₊ : ℝ) / (a * t) *
    (a * t * Real.log (1 + 1 / (a * t))))) = _
  rw [(tail t ht.le _).tsum_eq, mul_comm x (a * t), ← mul_assoc, div_mul_cancel₀ _ hat.ne',
    ← mul_neg, ← Real.log_inv, one_add_div hat.ne', inv_div, add_comm (a * t),
    ← Real.log_pow, Real.exp_log (by positivity)]

end SurvivingClone
