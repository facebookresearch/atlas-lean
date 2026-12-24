/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.CurrentFluctuationBoundCurrentRateLe
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import MathlibExt.Analysis.Calculus.QuadraticSupportThresholds

/-!
# Thermodynamic uncertainty for generalized currents

Scaling the stationary current gives a quadratic upper support for the real rate at its
minimum. The sharp coefficient of a tangent quadratic then bounds the curvature there.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.CurrentFluctuationBoundWanted

open Finset Filter Topology
open scoped ENNReal

variable {N : ℕ}

/-- The total entropy production rate `Σ^π = ∑_{y<z} j^π(y, z) F(y, z)`. -/
noncomputable def entropyRate (r : Fin N → Fin N → ℝ) (π : Fin N → ℝ) : ℝ :=
  ∑ e ∈ edges r, meanCurrent r π e.1 e.2 * force r π e.1 e.2

/-- The generalized current `j_d = ∑_{y<z} d(y, z) j(y, z)`. -/
noncomputable def generalizedCurrent (r : Fin N → Fin N → ℝ) (d j : Fin N → Fin N → ℝ) : ℝ :=
  ∑ e ∈ edges r, d e.1 e.2 * j e.1 e.2

/-- The rate function of a generalized current, `I(j_d = x) = inf {I(j) | j conservative with
∑_{y<z} d(y, z) j(y, z) = x}`, with values in `[0, ∞]`. On an infeasible value `x`, attained by no
conservative current (for example `d = 0` and `x ≠ 0`), the infimum is over the empty set and the
rate is `+∞`. In the setting `Setting r π`, where `π` is stationary, `j_d^π ≠ 0` makes every real
`x` feasible (scale the stationary current `j^π`, which stationarity makes conservative), and the
rate is then finite by `generalizedRate_le`. A nonzero `j_d^p` for a law `p` that is not
stationary gives neither: with two states, unit rates both ways, `d = 1` and `p = (3/4, 1/4)`,
`j^p ≠ 0`, yet the only conservative current is `0`, so the rate at `x = 1` is `+∞`. -/
noncomputable def generalizedRate (r : Fin N → Fin N → ℝ) (d : Fin N → Fin N → ℝ) (x : ℝ) :
    ℝ≥0∞ :=
  ⨅ (j : Fin N → Fin N → ℝ) (_ : Conservative r j ∧ generalizedCurrent r d j = x), currentRate r j

/-- **Thermodynamic uncertainty relation, curvature form** (Gingrich et al. 2016, Eq. (8)). In
the setting `Setting r π` (an ergodic chain, its stationary law `π`, and a nonzero stationary
current on every edge of positive rate), let `d` be a weight with `j_d^π ≠ 0` (so every `x` is
feasible and the rate `I(j_d = x)` is finite; the real-valued rate
function is `x ↦ (I(j_d = x)).toReal`), and suppose
this real rate function is differentiable near `j_d^π` and its derivative has derivative
`c = I''(j_d^π) > 0` at `j_d^π`. Then the reciprocal curvature satisfies
`(1 / I''(j_d^π)) Σ^π / (j_d^π)² ≥ 2`, i.e. `I''(j_d^π) ≤ Σ^π / (2 (j_d^π)²)`. This is a
statement about the large-deviation rate function. The source reads `1 / I''(j_d^π)` as the
asymptotic variance `Var(j_d)` of the time-averaged current (the second-order expansion of the
rate function at its minimum), which gives the stochastic uncertainty relation
`Var(j_d) Σ^π / (j_d^π)² ≥ 2`; that identification, a consequence of the large deviation
principle, is not stated here.

Source: Gingrich, Horowitz, Perunov and England (2016), Eq. (8). -/
public theorem uncertainty_relation (r : Fin N → Fin N → ℝ) (π : Fin N → ℝ) (h : Setting r π)
    (d : Fin N → Fin N → ℝ) (hd : generalizedCurrent r d (meanCurrent r π) ≠ 0)
    (hdiff : ∀ᶠ x in 𝓝 (generalizedCurrent r d (meanCurrent r π)),
      DifferentiableAt ℝ (fun y => (generalizedRate r d y).toReal) x)
    (c : ℝ) (hc : 0 < c)
    (h2 : HasDerivAt (deriv fun y => (generalizedRate r d y).toReal) c
      (generalizedCurrent r d (meanCurrent r π))) :
    2 ≤ 1 / c * entropyRate r π / generalizedCurrent r d (meanCurrent r π) ^ 2 := by
  let a := generalizedCurrent r d (meanCurrent r π)
  let f := fun x => (generalizedRate r d x).toReal
  let k := entropyRate r π / (4 * a ^ 2)
  have ha : a ≠ 0 := hd
  have hσ : 0 ≤ entropyRate r π := by
    apply sum_nonneg
    intro e he
    have hr := (mem_filter.mp he).2.2
    have hu := mul_pos (h.π_pos e.1) hr
    have hv := mul_pos (h.π_pos e.2) (h.r_symm_pos _ _ hr)
    unfold meanCurrent force
    rw [Real.log_div hu.ne' hv.ne']
    rcases le_total (π e.1 * r e.1 e.2) (π e.2 * r e.2 e.1) with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
        (sub_nonpos.mpr (Real.log_le_log hu hle))
    · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (Real.log_le_log hv hle))
  -- Use a multiple of the stationary current as a competitor in the contraction.
  have hsupport : ∀ᶠ x in 𝓝 a, f x ≤ k * (x - a) ^ 2 := by
    refine Eventually.of_forall fun x => ?_
    let j := fun y z => x / a * meanCurrent r π y z
    have hj : Conservative r j := by
      refine ⟨fun y z => ?_, fun y z hyz => ?_, fun y => ?_⟩
      · unfold j meanCurrent
        ring
      · have hzy : r z y = 0 := (h.r_nonneg z y).eq_of_not_lt (fun hp =>
          hyz.not_gt (h.r_symm_pos _ _ hp)) |>.symm
        simp [j, meanCurrent, hyz, hzy]
      · simp only [j, meanCurrent, ← mul_sum, sum_sub_distrib, h.stationary, sub_self,
          mul_zero]
    have hx : generalizedCurrent r d j = x := by
      calc
        generalizedCurrent r d j = x / a * generalizedCurrent r d (meanCurrent r π) := by
          rw [generalizedCurrent, generalizedCurrent, mul_sum]
          exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
        _ = x := div_mul_cancel₀ x ha
    refine ENNReal.toReal_le_of_le_ofReal (by unfold k; positivity) ?_
    unfold generalizedRate
    refine iInf_le_of_le j (iInf_le_of_le ⟨hj, hx⟩ ?_)
    refine (currentRate_le r π h j hj).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [show k * (x - a) ^ 2 = (x - a) ^ 2 / (4 * a ^ 2) * entropyRate r π by
      unfold k; ring, entropyRate, mul_sum]
    refine sum_congr rfl fun e he => ?_
    have hne := h.current_ne_zero e he
    dsimp only [j]
    field_simp
  have hzero : f a = 0 := le_antisymm (by simpa using hsupport.self_of_nhds)
    ENNReal.toReal_nonneg
  have hmin : IsLocalMin f a := Eventually.of_forall fun x => hzero ▸ ENNReal.toReal_nonneg
  have hcurv : c / 2 ≤ k := by
    apply (Real.isLUB_isGLB_tangent_quadratic_coefficients (f := f) (a := a) hdiff h2).2.1
    simpa only [Set.mem_ofPred_eq, hzero, hmin.deriv_eq_zero, zero_mul, zero_add] using hsupport
  calc
    (2 : ℝ) = 4 / c * (c / 2) := by field_simp; norm_num
    _ ≤ 4 / c * k := mul_le_mul_of_nonneg_left hcurv (by positivity)
    _ = 1 / c * entropyRate r π / a ^ 2 := by unfold k; ring

end WantedExt.Biology.Biophysics.CurrentFluctuationBoundWanted
