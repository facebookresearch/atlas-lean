/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar estimates for approach to the singular trait

A global forward trajectory `c` with `c' = v(c)` converges to zero if `c(t) * v(c(t))` is at most
`-k * c(t)²` for some fixed `k > 0` and every `t ≥ 0`. For the invasion test, when `0 < K < A`,
a resident at `x > 0` cannot be invaded from farther out by a step satisfying
`(A + K) * |y - x| < 2 * K * x`.
-/

@[expose] public section

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.CanonicalEquation
open Set Filter Topology

/-- Let `c` solve `c′(t) = v(c(t))` for all `t ≥ 0`. If `c(t) * v(c(t)) ≤ -k * c(t)²` on
that half-line for a fixed `k > 0`, then `c(t)` tends to zero as `t` tends to infinity. -/
theorem decay {c v : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt c (v (c t)) t)
    (hdis : ∀ t : ℝ, 0 ≤ t → c t * v (c t) ≤ -k * (c t) ^ 2) : Tendsto c atTop (𝓝 0) := by
  let E (t : ℝ) := c t ^ 2 * Real.exp (2 * k * t)
  have hE (t : ℝ) (ht : 0 ≤ t) : HasDerivAt E
      (2 * c t * v (c t) * Real.exp (2 * k * t) +
        c t ^ 2 * (Real.exp (2 * k * t) * (2 * k))) t := by
    have hd2 : HasDerivAt (c ^ 2) (2 * c t * v (c t)) t := by simpa using (hd t ht).pow 2
    have hex : HasDerivAt (fun s : ℝ => Real.exp (2 * k * s))
        (Real.exp (2 * k * t) * (2 * k)) t := by
      simpa using ((hasDerivAt_id' t).const_mul (2 * k)).exp
    exact hd2.mul hex
  have hmono : AntitoneOn E (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht => (hE t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hE t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have hh := mul_le_mul_of_nonneg_right (hdis t (interior_subset ht)) (Real.exp_pos (2 * k *
      t)).le
    linarith only [hh]
  have hbound (t : ℝ) (ht : 0 ≤ t) : c t ^ 2 ≤ c 0 ^ 2 * Real.exp (-(2 * k * t)) := by
    have hstep := hmono (a := 0) (b := t) (by simp) ht ht
    simp only [E, mul_zero, Real.exp_zero, mul_one] at hstep
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact hstep
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(2 * k * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity :
      0 < 2 * k))
  have hsq : Tendsto (fun t : ℝ => c t ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun t => sq_nonneg (c t)))
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hbound t ht)
    simpa using hexp.const_mul (c 0 ^ 2)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.norm_eq_abs, Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.CanonicalEquation

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.InvasionCone

/-- Assume `0 < K < A`, `x > 0`, and `(A + K) * |y - x| < 2 * K * x`. If the forward
invasion product `(y - x) * (A * (y - x) - K * (x + y))` is positive, then `|y| < |x|` and the
product with `x` and `y` exchanged is not positive. -/
theorem inward_test_pos {A K x y : ℝ} (hK : 0 < K) (hA : K < A) (hx : 0 < x)
    (hstep : (A + K) * |y - x| < 2 * K * x)
    (hi : 0 < (y - x) * (A * (y - x) - K * (x + y))) :
    |y| < |x| ∧ ¬ 0 < (x - y) * (A * (x - y) - K * (y + x)) := by
  have hlen : |y - x| < x := by
    apply lt_of_mul_lt_mul_left (a := 2 * K)
    · exact (mul_le_mul_of_nonneg_right (by linarith only [hA]) (abs_nonneg _)).trans_lt hstep
    · linarith only [hK]
  have hy : 0 < y := by linarith only [(abs_lt.mp hlen).1]
  have hlt : y < x := by
    by_contra! hge
    have hdel : 0 ≤ y - x := sub_nonneg.mpr hge
    rw [abs_of_nonneg hdel] at hstep
    have hsg : A * (y - x) - K * (x + y) ≤ 0 := by
      nlinarith only [hstep, mul_nonneg hK.le hdel]
    exact hi.not_ge (mul_nonpos_of_nonneg_of_nonpos hdel hsg)
  rw [abs_of_neg (sub_neg.mpr hlt)] at hstep
  refine ⟨by simpa [abs_of_pos hx, abs_of_pos hy] using hlt, ?_⟩
  exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlt.le) (by linarith only
      [hstep]))

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.InvasionCone
