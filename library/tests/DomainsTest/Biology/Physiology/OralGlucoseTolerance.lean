/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.OralGlucoseTolerance
import Mathlib.Tactic.NormNum

open Domains.Biology.Physiology.OralGlucoseTolerance
open MathlibExt.Biology.Dynamics.GoldbeterKoshland (hill)
open scoped NNReal

variable (p : Parameters) (t S : ℝ≥0) (J : ℝ≥0 → ℝ≥0) (L : ℝ≥0) (G : {x : ℝ // 0 < x}) (I : ℝ≥0)

-- No transfer reaches the ileum before the transit time.
example (ht : t < NNReal.mk p.τ.val p.τ.property.le) :
    (rates p t S J L G I).2.2.1 = -(p.kgl.val * L) := by
  simp [rates, ht]

-- At the breakpoint it is the initial jejunal amount, not the current one, that arrives.
example :
    (rates p (NNReal.mk p.τ.val p.τ.property.le) S J L G I).2.2.1 =
      p.kjl.val * J 0 - p.kgl.val * L := by
  simp [rates]

-- Absorption contributes to the blood glucose rate in addition to hepatic production.
example : (rates p t S J L G I).2.2.2.1 =
    -(p.kxg.val + p.kxgi.val * I) * G.val + p.kLambda.val / (p.k₂.val + G.val) +
      p.η.val * (p.kgj.val * J t + p.kgl.val * L) := rfl

-- With no absorption, the insulin rate vanishes at the basal concentrations.
example : (rates p t S (fun _ ↦ 0) 0 p.Gb (NNReal.mk p.Ib.val p.Ib.property.le)).2.2.2.2 = 0 := by
  have hb := Real.rpow_pos_of_pos p.β.property p.γ.val
  simp only [rates, NNReal.coe_zero, NNReal.coe_mk, mul_zero, add_zero, div_self p.Gb.property.ne',
    div_self p.Ib.property.ne', hill, Real.one_rpow]
  rw [add_comm (1 : ℝ), mul_one_div_cancel (add_pos hb zero_lt_one).ne', sub_self, mul_zero]

-- At t = 2, J(t) = 3 but J(t - τ) = 2. Absorption is 22 and the Hill input is 27/2.
example :
    let params : Parameters := {
      kjs := ⟨2, by norm_num⟩, kjl := ⟨3, by norm_num⟩, τ := ⟨1, zero_lt_one⟩,
      kgj := ⟨4, by norm_num⟩, kgl := ⟨5, by norm_num⟩, η := ⟨1, zero_lt_one⟩,
      kxg := ⟨2, by norm_num⟩, kxgi := ⟨1, zero_lt_one⟩, kLambda := ⟨12, by norm_num⟩,
      k₂ := ⟨1, zero_lt_one⟩, Gb := ⟨2, by norm_num⟩, Ib := ⟨3, by norm_num⟩,
      fgj := ⟨1, zero_lt_one⟩, kxi := ⟨2, by norm_num⟩, β := ⟨2, by norm_num⟩,
      γ := ⟨1, zero_lt_one⟩ }
    rates params 2 3 (fun s ↦ s + 1) 2 ⟨5, by norm_num⟩ 1 = (-6, -15, -4, 9, 424 / 31) := by
  norm_num [rates, hill, NNReal.coe_sub]
