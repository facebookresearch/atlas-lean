/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.CognitionHoldUp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Costly cognition and hold-up: an instance

The parameters `v = 10`, `c = 2`, `Δ = 4`, `a = 1`, `ρ = β = σ = 1/2` and the cognition cost
`T(b) = b² / (1 - b)`, with `T'(b) = 1 / (1 - b)² - 1` and `T''(b) = 2 / (1 - b)³`, satisfy the
hypotheses of `cognition_holdUp`, which then gives the solution of the first-order condition and
the efficient intensity.
-/

@[expose] public section

namespace DomainsTest.Economics.CognitionHoldUp

open Set Filter Topology Domains.Economics.CognitionHoldUp

/-- The parameters `v = 10`, `c = 2`, `Δ = 4`, `a = 1` and `ρ = β = σ = 1/2`. -/
noncomputable def params : Params where
  v := 10
  c := 2
  Δ := 4
  a := 1
  ρ := 1 / 2
  β := 1 / 2
  σ := 1 / 2
  Δ_pos := by norm_num
  a_nonneg := by norm_num
  a_lt_Δ := by norm_num
  ρ_pos := by norm_num
  ρ_lt_one := by norm_num
  β_nonneg := by norm_num
  σ_pos := by norm_num
  β_add_σ := by norm_num
  gains_pos := by norm_num

/-- The cognition cost `T(b) = b² / (1 - b)`. -/
noncomputable def cost (b : ℝ) : ℝ := b ^ 2 / (1 - b)

/-- Its derivative `T'(b) = 1 / (1 - b)² - 1`. -/
noncomputable def cost' (b : ℝ) : ℝ := ((1 - b) ^ 2)⁻¹ - 1

/-- Its second derivative `T''(b) = 2 / (1 - b)³`. -/
noncomputable def cost'' (b : ℝ) : ℝ := 2 / (1 - b) ^ 3

/-- The cost `b² / (1 - b)` is a cognition cost for these parameters. -/
theorem isCognitionCost : IsCognitionCost params cost cost' cost'' where
  hasDerivAt b hb := by
    have hb1 : 1 - b ≠ 0 := by linarith [hb.2]
    have h := (hasDerivAt_pow 2 b).div ((hasDerivAt_id' b).const_sub 1) hb1
    convert h using 1
    · funext x
      simp [cost]
    · unfold cost'
      field_simp
      ring
  hasDerivAt_deriv b hb := by
    have hb1 : 1 - b ≠ 0 := by linarith [hb.2]
    have h := ((((hasDerivAt_id' b).const_sub 1).pow 2).inv (pow_ne_zero 2 hb1)).sub_const 1
    convert h using 1
    · funext x
      simp [cost']
    · unfold cost''
      simp only [Pi.pow_apply]
      field_simp
      ring
  zero := by simp [cost]
  deriv_zero := by simp [cost']
  tendsto_atTop := by
    have h1 : Tendsto (fun b : ℝ => 1 - b) (𝓝[<] 1) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have : Tendsto (fun b : ℝ => 1 - b) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with b hb
        exact sub_pos.2 hb
    have h2 : Tendsto (fun b : ℝ => b ^ 2) (𝓝[<] 1) (𝓝 1) := by
      have : Tendsto (fun b : ℝ => b ^ 2) (𝓝 1) (𝓝 (1 ^ 2)) := (continuous_pow 2).tendsto 1
      rw [one_pow] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h3 := Filter.Tendsto.pos_mul_atTop one_pos h2 (tendsto_inv_nhdsGT_zero.comp h1)
    refine h3.congr fun b => ?_
    simp only [Function.comp, cost, div_eq_mul_inv]
  lt_secondDeriv b hb := by
    have hb0 := hb.1
    have hb1 := hb.2
    simp only [params]
    have hpos : 0 < 1 - b := by linarith
    have hcube : (1 - b) ^ 3 ≤ 1 := pow_le_one₀ hpos.le (by linarith)
    have hsq : 1 / 4 ≤ (1 - 1 / 2 * b) ^ 2 := by nlinarith
    calc (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2) * (1 / 2) * 4 / (1 - 1 / 2 * b) ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
      _ < 2 := by norm_num
      _ ≤ cost'' b := by
          unfold cost''
          rw [le_div_iff₀ (by positivity)]
          linarith

/-- The first-order condition has a solution in `(0, 1)` for this instance. -/
example : ∃ b ∈ Ioo (0 : ℝ) 1, cost' b = params.ρ * params.a + params.ρ *
    (params.holdUp - params.ρ * (1 - b) / (1 - params.ρ * b) * params.σ * params.Δ) :=
  (cognition_holdUp params isCognitionCost).2.1

/-- The efficient intensity `b̂`, with `T'(b̂) = ρ a`, exists and is unique for this instance. -/
example : ∃! bh, bh ∈ Ico (0 : ℝ) 1 ∧ cost' bh = params.ρ * params.a :=
  (cognition_holdUp params isCognitionCost).2.2.2.2.1

/-- The posterior after no cognition is the prior: `ρ̂(0) = ρ`. -/
example : params.posterior 0 = 1 / 2 := by
  simp [Params.posterior, params]

/-- The hold-up `h = σ (Δ - a)` is `3/2`. -/
example : params.holdUp = 3 / 2 := by
  simp [Params.holdUp, params]
  norm_num

end DomainsTest.Economics.CognitionHoldUp
