/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.DengueVectorDemography
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum

/-!
# Tests for the vector demography of a dengue model with an early-life stage

With $\delta = \mu_e = \mu_v = 1$, so that $\phi = 2$, and the egg-laying function
$g(N) = 4 / (1 + N^2)$: the point $(1, 1)$ is a positive vector state, since $g(1) = 2$; its vector
demographic number is $0$, so it is locally exponentially stable; and the vector-free state is
unstable, since $g(0) = 4 > 2$.
-/

namespace DomainsTest.Biology.DengueVectorDemography

open MathlibExt.Analysis.ODE
open Domains.Biology.Epidemiology.DengueVectorDemography

/-- The egg-laying function `4 / (1 + N ^ 2)`. -/
private noncomputable def gEx (N : ℝ) : ℝ := 4 / (1 + N ^ 2)

/-- The egg–adult field with `δ = μe = μv = 1`. -/
private noncomputable def fieldEx (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![z 1 * gEx (z 1) - (1 + 1) * z 0, 1 * z 0 - 1 * z 1]

private theorem contDiff_gEx : ContDiff ℝ 1 gEx :=
  contDiff_const.div (contDiff_const.add (contDiff_id.pow 2)) fun x => by positivity

private theorem hasDerivAt_mul_gEx : HasDerivAt (fun x => x * gEx x) 0 1 := by
  have hden : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * 1) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).const_add 1
  have hg : HasDerivAt gEx ((0 * (1 + 1 ^ 2) - 4 * (2 * 1)) / (1 + 1 ^ 2) ^ 2) 1 :=
    (hasDerivAt_const (1 : ℝ) (4 : ℝ)).div hden (by norm_num)
  have h := (hasDerivAt_id' (1 : ℝ)).mul hg
  convert h using 1
  norm_num [gEx]

/-- The positive vector state `(1, 1)` is locally exponentially stable. -/
theorem positiveState_stable : IsLocallyExponentiallyStable fieldEx ![1, 1] := by
  have h := (vectorState_stability 1 1 1 one_pos one_pos one_pos gEx contDiff_gEx fieldEx
    fun z => rfl).2.2.2.1 1 one_pos (by norm_num [gEx]) (by
      rw [hasDerivAt_mul_gEx.deriv]
      norm_num)
  simpa using h

/-- The vector-free state is unstable. -/
theorem vectorFree_unstable :
    ∃ ε > 0, ∀ η > 0, ∃ z₀ : Fin 2 → ℝ, ‖z₀ - 0‖ < η ∧ ∃ T : ℝ, 0 ≤ T ∧
      ∃ x : ℝ → Fin 2 → ℝ, x 0 = z₀ ∧ (∀ t ∈ Set.Icc 0 T, HasDerivAt x (fieldEx (x t)) t) ∧
        ε ≤ ‖x T - 0‖ :=
  (vectorFree_stability 1 1 1 one_pos one_pos one_pos gEx contDiff_gEx fieldEx
    fun z => rfl).2.2 (by norm_num [gEx])

end DomainsTest.Biology.DengueVectorDemography
