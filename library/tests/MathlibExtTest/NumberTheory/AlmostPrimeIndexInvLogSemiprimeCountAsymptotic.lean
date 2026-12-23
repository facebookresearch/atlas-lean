/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AlmostPrimeIndexInvLogSemiprimeCountAsymptotic
import Mathlib.Tactic.FieldSimp

/-! # A scaled limit for the reciprocal logarithm of the semiprime count -/

namespace MathlibExtTest.NumberTheory.AlmostPrimeIndexInvLogSemiprimeCountAsymptotic

open Filter Asymptotics Topology Real MetaMathlibExt

example : Tendsto (fun x : ℝ => (log x ^ 2 * log (log x)) *
      (1 / log (almostPrimeCounting 2 ⌊x⌋₊) -
        1 / log x * (1 + log (log x) / log x - log (log (log x)) / log x -
          meisselMertensConstant / (log x * log (log x))))) atTop (𝓝 0) := by
  let scale (x : ℝ) := log x ^ 2 * log (log x)
  have h := (isBigO_refl scale atTop).mul inv_log_semiprime_count_asymptotic
  have hloglog : Tendsto (fun x : ℝ => log (log x)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  have he : (fun x : ℝ => scale x * (1 / (log x ^ 2 * log (log x) ^ 2))) =ᶠ[atTop]
      fun x => (log (log x))⁻¹ := by
    filter_upwards [tendsto_log_atTop.eventually_gt_atTop 0,
      hloglog.eventually_gt_atTop 0] with x hx hy
    dsimp [scale]
    field_simp
  exact (h.congr' EventuallyEq.rfl he).trans_tendsto hloglog.inv_tendsto_atTop

end MathlibExtTest.NumberTheory.AlmostPrimeIndexInvLogSemiprimeCountAsymptotic
