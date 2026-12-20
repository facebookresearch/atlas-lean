/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.DaynekaGargJusko
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.ODE.ScalarLinearIntegratingFactor

/-! Importing-client tests of the constructed indirect responses and their exact initial slopes. -/

namespace DomainsTest.Biology.Biophysics.DaynekaGargJusko

open Domains.Biology.Biophysics.IndirectResponse
open MathlibExt.Biology.Biophysics.Pharmacodynamics
open WantedExt.Biology.Biophysics.DaynekaGargJuskoWanted

-- This profile is discontinuous at zero from the left. The contract concerns only nonnegative time.
private noncomputable def dose (t : ℝ) : ℝ := if t < 0 then -1 else 1

private theorem dose_of_nonneg {t : ℝ} (ht : 0 ≤ t) : dose t = 1 := by
  simp [dose, not_lt.mpr ht]

private noncomputable def constructed (m : Model) :
    {R : ℝ → ℝ // IsSolution m dose R 2 1 1 1 1 1 2} :=
  indirectResponse m dose 2 1 1 1 1 1 2
    (continuousOn_const.congr fun _ ht => dose_of_nonneg ht)
    (fun _ ht => by rw [dose_of_nonneg ht]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example (m : Model) : (constructed m).val 0 = 2 := by
  simpa [baseline] using (constructed m).property.1

private theorem derivative_at_zero (m : Model) :
    HasDerivAt (constructed m).val (modelRHS m 2 1 1 1 1 1 2 1 2) 0 := by
  have hr : (constructed m).val 0 = 2 := by
    simpa [baseline] using (constructed m).property.1
  simpa only [dose_of_nonneg (le_refl (0 : ℝ)), hr] using
    (constructed m).property.2 0 (le_refl (0 : ℝ))

example : HasDerivAt (constructed .I).val (-1) 0 := by
  convert derivative_at_zero .I using 1
  norm_num [modelRHS, inhibFactor, response_eq, Real.rpow_one]

example : HasDerivAt (constructed .II).val 1 0 := by
  convert derivative_at_zero .II using 1
  norm_num [modelRHS, inhibFactor, response_eq, Real.rpow_one]

example : HasDerivAt (constructed .III).val 2 0 := by
  convert derivative_at_zero .III using 1
  norm_num [modelRHS, stimFactor, response_eq, Real.rpow_one]

example : HasDerivAt (constructed .IV).val (-2) 0 := by
  convert derivative_at_zero .IV using 1
  norm_num [modelRHS, stimFactor, response_eq, Real.rpow_one]

example : (constructed .I).val 1 = 1 + Real.exp (-1) := by
  have field (y : ℝ) : modelRHS .I 2 1 1 1 1 1 2 1 y = 1 - 1 * y := by
    norm_num [modelRHS, inhibFactor, response_eq, Real.rpow_one]
  have hresponse (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivWithinAt (constructed .I).val (1 - 1 * (constructed .I).val t) (Set.Icc 0 1) t := by
    have h := (constructed .I).property.2 t ht.1
    rw [dose_of_nonneg ht.1, field] at h
    exact h.hasDerivWithinAt
  have hexp (t : ℝ) :
      HasDerivWithinAt (fun t : ℝ => 1 + Real.exp (-t)) (1 - 1 * (1 + Real.exp (-t)))
        (Set.Icc 0 1) t := by
    convert ((hasDerivAt_id t).neg.exp.const_add 1).hasDerivWithinAt using 1
    · rfl
    · change 1 - 1 * (1 + Real.exp (-t)) = Real.exp (-t) * -1
      ring
  have hzero : (constructed .I).val 0 = 1 + Real.exp (-0) := by
    have hbase := (constructed .I).property.1
    norm_num [baseline] at hbase ⊢
    exact hbase
  exact MathlibExt.Analysis.ODE.eqOn_Icc_of_hasDerivWithinAt_linear (A := id)
    (c := fun _ => 1) (k := fun _ => 1) (fun t _ => (hasDerivAt_id t).hasDerivWithinAt)
    hresponse (fun t _ => hexp t) hzero (by norm_num)

end DomainsTest.Biology.Biophysics.DaynekaGargJusko
