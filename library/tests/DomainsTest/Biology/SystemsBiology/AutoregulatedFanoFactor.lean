/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.AutoregulatedFanoFactor

/-! # Tests for the Fano factor of autoregulated protein expression -/

namespace DomainsTest.Biology.SystemsBiology.AutoregulatedFanoFactor

open Domains.Biology.SystemsBiology.AutoregulatedFanoFactor

-- Two genes and all rates `1`: the equilibrium is `1` both without feedback and under negative
-- feedback.
private noncomputable def ex : Parameters where
  M := 2
  κOn := 1
  κOff := 1
  κRep := 1
  κAct := 1
  κ₂ := 1
  ν₂ := 1
  κ₃ := 1
  ν₃ := 1
  M_pos := two_pos
  κOn_pos := one_pos
  κOff_pos := one_pos
  κRep_pos := one_pos
  κAct_pos := one_pos
  κ₂_pos := one_pos
  ν₂_pos := one_pos
  κ₃_pos := one_pos
  ν₃_pos := one_pos

-- Under negative feedback the drift at `1` is `2 / (1 + 1) - 1 = 0`.
private theorem drift_negative_one : ex.drift .repression 1 = 0 := by
  rw [Parameters.drift_def, Parameters.meanMRNA_negative]
  norm_num [ex]

-- Without feedback the drift at `1` is `2 / (1 + 1) - 1 = 0`.
private theorem drift_unregulated_one : ex.drift .none 1 = 0 := by
  rw [Parameters.drift_def, Parameters.meanMRNA_unregulated]
  norm_num [ex]

-- `1` is the only positive equilibrium under negative feedback.
example (v : ℝ) (hv : 0 < v) (h : ex.drift .repression v = 0) : v = 1 :=
  ex.existsUnique_drift_negative_eq_zero.unique ⟨hv, h⟩ ⟨one_pos, drift_negative_one⟩

-- Without feedback the Fano factor at `1` is `(1/2 + 2 + 1 + 1) / 2 = 9/4`.
example : ex.fanoFactor .none 1 = 9 / 4 := by
  rw [Parameters.fanoFactor_def, (ex.hasDerivAt_drift_unregulated 1).deriv,
    Parameters.effectiveDiffusion_unregulated]
  norm_num [ex]

-- Under negative feedback the Fano factor at `1` is `(1/2 + 2 + 1 + 1) / (2 (1/2 + 1)) = 3/2`.
example : ex.fanoFactor .repression 1 = 3 / 2 := by
  rw [Parameters.fanoFactor_def, (ex.hasDerivAt_drift_negative zero_le_one).deriv,
    Parameters.effectiveDiffusion_negative, Parameters.meanMRNA_negative]
  norm_num [ex]

example : 1 / 2 < ex.fanoFactor .repression 1 :=
  ex.one_half_lt_fanoFactor_negative one_pos drift_negative_one

-- Hence `9/8 < 3/2 < 9/4`.
example : ex.fanoFactor .repression 1 ∈
    Set.Ioo (ex.fanoFactor .none 1 / 2) (ex.fanoFactor .none 1) :=
  ex.fanoFactor_negative_mem_Ioo one_pos drift_negative_one drift_unregulated_one

-- Under positive feedback the mean mRNA level at `1` is `2 / (1 + 1) = 1` and the effective
-- diffusion coefficient is `1 * (2 / 4 + 2 + 1) + 1 = 9/2`.
example : ex.meanMRNA .activation 1 = 1 := by
  rw [Parameters.meanMRNA_positive]
  norm_num [ex]

example : ex.effectiveDiffusion .activation 1 = 9 / 2 := by
  rw [Parameters.effectiveDiffusion_positive]
  norm_num [ex]

end DomainsTest.Biology.SystemsBiology.AutoregulatedFanoFactor
