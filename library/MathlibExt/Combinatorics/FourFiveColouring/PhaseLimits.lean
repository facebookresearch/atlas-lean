/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.TerminalFresh
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose both time windows before the size $n$ tends to infinity. -/

@[expose] public section

namespace FourFiveColouring

namespace PhaseLimits

open Finset Filter TestTrajectory GroupedMoment SharedAsymptotic

private theorem estimate (r : ℕ) : error r ≤ 1000000 * ((r : ℝ) + 1)^4 := by
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  have hl : Real.log 4 ≤ 4 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)).trans (by norm_num)
  have p := mul_le_mul_of_nonneg_left hl hr
  norm_num [error, slack, sum_insert] at ⊢
  nlinarith only [p, hr, sq_nonneg (r : ℝ), pow_nonneg hr 3, pow_nonneg hr 4]

/-- **Sublinear fluctuation in the coverage tests.** At moment order $\lceil10\log n\rceil$, the
coverage error divided by $n$ tends to zero as $n$ tends to infinity.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.2, properties (III)–(V))][joosMubayi2024] for the application; the formulation here
is derived. -/
theorem error_ratio : Tendsto (fun n : ℕ => error (order n) / (n : ℝ)) atTop (nhds 0) := by
  have loglim : Tendsto (fun n : ℕ => Real.log (n : ℝ)^4 / (n : ℝ)) atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (s := 1) zero_lt_one).tendsto_div_nhds_zero
    simpa [Function.comp_def, Real.rpow_natCast] using h.comp tendsto_natCast_atTop_atTop
  have upper := loglim.const_mul (1000000 * 12^4 : ℝ)
  rw [mul_zero] at upper
  apply squeeze_zero' _ _ upper
  · filter_upwards with n
    have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    dsimp [error, slack]; positivity
  · have grow : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [grow.eventually_ge_atTop 1] with n hn
    have ho : (order n : ℝ) < 10 * Real.log (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have b : (order n : ℝ) + 1 ≤ 12 * Real.log (n : ℝ) := by linarith
    calc
      _ ≤ 1000000 * (12 * Real.log (n : ℝ))^4 / n := div_le_div_of_nonneg_right
        ((estimate _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b 4)
          (by norm_num))) (Nat.cast_nonneg _)
      _ = _ := by ring

/- For any fixed exposure contraction $c<1$ and any requested fraction $b>0$, there is
one fixed window length $m$ for which the vertex and mixed bounds after $2m$ rounds are
both at most $bn$ for all sufficiently large $n$. -/
private theorem choose_windows {c b : ℝ} (hc' : c < 1) (hb : 0 < b) :
    ∃ m : ℕ, ∀ᶠ n : ℕ in atTop,
      let E := error (order n)
      let v := c^m * (n : ℝ) + m*E
      v ≤ b*n ∧ c^m * (4*n) + m*E + 4*v ≤ b*n := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < b/16 by positivity) hc'
  refine ⟨m, ?_⟩
  have lim := error_ratio.const_mul (m : ℝ)
  rw [mul_zero] at lim
  filter_upwards [lim.eventually_lt_const (show 0 < b / 16 by positivity),
    eventually_ge_atTop 1] with n h hn
  have pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have e : (m : ℝ) * error (order n) < b / 16 * n := by
    apply (div_lt_iff₀ pos).mp
    simpa [mul_div_assoc] using h
  have p := mul_le_mul_of_nonneg_right hm.le pos.le
  dsimp only
  constructor <;> linarith only [e, p, mul_nonneg hb.le pos.le]

end PhaseLimits

end FourFiveColouring
