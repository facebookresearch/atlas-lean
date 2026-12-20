/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Physiology.InhibitoryEntericModulation
import MathlibExt.Analysis.ODE.ScalarLinearIntegratingFactor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the inhibitory enteric modulation subsystem

* The SK gate starts at `dSK₀`, for any parameters and calcium input.
* With a constant calcium level `c ≥ 0`, the SK gate is the exponential relaxation
  `d∞ + (dSK₀ - d∞) e^{-(0.047 c + 0.013) t}` for `t ≥ 0`, where
  `d∞ = 0.81 c / (c ^ nSK + caSK ^ nSK)`: both solve the gate equation on `[0, t]` from `dSK₀`.
* The gate equation holds outside the other assumptions of the subsystem: with the exponent
  `nSK = -1`, the initial value `2`, outside `[0, 1]`, and the calcium input `s ↦ s`, which
  vanishes at the left endpoint of `[0, 1]`, the one-sided derivative there is `-0.026`.
* For admissible data the construction satisfies its relations: the gate starts at `1 / 2`, the
  coupling current is `10` and the SK time constant is `1 / 0.06` at time `0`.
-/

open Set
open WantedExt.Biology.InhibitoryEntericModulationWanted

namespace DomainsTest.Biology.Physiology.InhibitoryEntericModulation

/-- The SK gate starts at `dSK₀`, whatever the parameters and the calcium input. -/
example (caSK nSK dSK₀ : ℝ) (caI : ℝ → ℝ) : skGateSolution caSK nSK dSK₀ caI 0 = dSK₀ :=
  skGateSolution_zero caSK nSK dSK₀ caI

/-- With a constant calcium level `c ≥ 0`, the SK gate relaxes exponentially towards its steady
state `0.81 c / (c ^ nSK + caSK ^ nSK)`, at the rate `0.047 c + 0.013`. -/
example {caSK nSK dSK₀ c t : ℝ} (hcaSK : 0 < caSK) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    skGateSolution caSK nSK dSK₀ (fun _ => c) t =
      0.81 * c / (c ^ nSK + caSK ^ nSK) +
        (dSK₀ - 0.81 * c / (c ^ nSK + caSK ^ nSK)) * Real.exp (-(0.047 * c + 0.013) * t) := by
  refine MathlibExt.Analysis.ODE.eqOn_Icc_of_hasDerivWithinAt_linear (a := 0) (b := t)
    (A := fun s => (0.047 * c + 0.013) * s) (c := fun _ => 0.047 * c + 0.013)
    (k := fun _ => 0.81 * c / (c ^ nSK + caSK ^ nSK) * (0.047 * c + 0.013))
    (fun s _ => ((hasDerivAt_id' s).const_mul (0.047 * c + 0.013)).hasDerivWithinAt.congr_deriv
      (mul_one _))
    (fun s hs => (hasDerivWithinAt_skGateSolution nSK dSK₀ hcaSK continuousOn_const
      (fun _ _ => hc) hs).congr_deriv ?_)
    (fun s _ => ((((hasDerivAt_id' s).const_mul (-(0.047 * c + 0.013))).exp.const_mul
      (dSK₀ - 0.81 * c / (c ^ nSK + caSK ^ nSK))).const_add
        (0.81 * c / (c ^ nSK + caSK ^ nSK))).hasDerivWithinAt.congr_deriv ?_)
    (by simp) ⟨ht, le_rfl⟩
  · rw [div_div_eq_mul_div, div_one]
    ring
  · ring

/-- The gate equation does not need the subsystem's other assumptions: with the exponent
`nSK = -1`, the initial value `2` and the calcium input `s ↦ s`, which vanishes at `0`, the gate
has the one-sided derivative `(0 - 2) · 0.013 = -0.026` at the left endpoint of `[0, 1]`. -/
example : HasDerivWithinAt (skGateSolution 1 (-1) 2 fun s => s) (-0.026) (Icc 0 1) 0 :=
  (hasDerivWithinAt_skGateSolution (caI := fun s => s) (-1) 2 one_pos (continuousOn_id' _)
    (fun _ hs => hs.1) ⟨le_rfl, zero_le_one⟩).congr_deriv (by norm_num)

-- Admissible data: `tEnd = 1`, `fMax = 10`, `pISMC = 1`, `ca0 = caSK = 1`, `h = nSK = 2`, unit
-- gains and conductances, `eK = -90`, `dSK₀ = 1 / 2`, and the constant inputs `fi = 5`,
-- `caI = 1`, `vSMC = -60` and `vICC = -50`.
private noncomputable def admissible :=
  inhibitoryEntericModulation 1 10 1 1 1 2 2 1 1 1 1 1 (-90) (1 / 2) (fun _ => 5) (fun _ => 1)
    (fun _ => -60) (fun _ => -50) one_pos (by norm_num) one_ne_zero one_pos one_pos two_pos
    two_pos zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one continuousOn_const
    continuousOn_const continuousOn_const continuousOn_const
    (fun _ _ => ⟨by norm_num, by norm_num⟩) (fun _ _ => zero_le_one) ⟨by norm_num, by norm_num⟩

/-- For the admissible data, the gate starts at `1 / 2`, and at time `0` the coupling current is
`1 · (-50 - (-60)) = 10` and the SK time constant is `1 / (0.047 + 0.013) = 1 / 0.06`. -/
example : admissible.1.skGate 0 = 1 / 2 ∧ admissible.1.couplingCurrent 0 = 10 ∧
    admissible.1.skTimeConstant 0 = 1 / 0.06 := by
  have h := admissible.2.2 0 ⟨le_rfl, zero_le_one⟩
  refine ⟨admissible.2.1, ?_, ?_⟩
  · rw [h.1]
    norm_num
  · rw [h.2.2.2.2.2.2.2.1]
    norm_num

end DomainsTest.Biology.Physiology.InhibitoryEntericModulation
