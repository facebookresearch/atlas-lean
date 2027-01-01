/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.Actuarial.InvestmentReinsuranceRuin

/-!
# Tests for the ruin model with investment and proportional reinsurance

The parameters are satisfiable, for instance with the reinsurance premium rate
`c(b) = 2 (1 - b)`. With no investment and full retention, the surplus is the classical risk
process plus the Brownian integral of the zero investment. For a solution of the
Hamilton–Jacobi–Bellman equation, the feedback investment is nonnegative and maximizes the
bracket.
-/

open MeasureTheory Filter Topology Set Actuarial.InvestmentReinsuranceRuin
open Actuarial.LundbergStockInvestment (reserve localBrownianIntegral)
open scoped ENNReal NNReal

namespace DomainsTest.Economics.Actuarial.InvestmentReinsuranceRuin

-- Premium rate, claim rate, drift and volatility `1`, and the reinsurance premium rate
-- `c(b) = 2 (1 - b)`, which exceeds `c = 1` exactly for `b < 1/2`.
private noncomputable def params₀ : Params where
  c := 1
  rate := 1
  μ := 1
  σ := 1
  cost b := ENNReal.ofReal (2 * (1 - b))
  c_pos := one_pos
  rate_pos := one_pos
  μ_pos := one_pos
  σ_pos := one_pos
  antitoneOn_cost := fun _ _ _ _ hxy ↦ ENNReal.ofReal_le_ofReal (by linarith)
  continuousOn_cost := (ENNReal.continuous_ofReal.comp (by fun_prop)).continuousOn
  cost_one := by simp
  tendsto_cost_div := by
    refine ⟨2, by norm_num, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with b (hb : b < 1)
    have h0 : ENNReal.ofReal (1 - b) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.mul_div_cancel_right h0 ENNReal.ofReal_ne_top]
  exists_threshold := ⟨1 / 2, by norm_num, fun b _ ↦
    ⟨fun h ↦ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith),
      fun h ↦ ENNReal.ofReal_le_ofReal (by linarith)⟩⟩

-- Full retention `b = 1`, whose premium rate is `c(1) = 0`.
private def fullRetention : FiniteRetention params₀ :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [params₀.cost_one]; exact ENNReal.zero_lt_top⟩

variable {Ω : Type*} [MeasurableSpace Ω]

-- With no investment and full retention, the surplus is the classical risk process plus the
-- Brownian integral of the zero investment.
example (P : Measure Ω) (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : ℝ≥0 → Ω → ℕ)
    (Y : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (u : ℝ) (t : ℝ≥0) (ω : Ω) :
    surplus params₀ P F N Y W (fun _ _ ↦ 0) (fun _ _ ↦ fullRetention) u t ω =
      reserve N Y 1 u t ω + localBrownianIntegral P F W (fun _ _ ↦ 0) t ω := by
  rw [surplus_eq, reserve]
  simp [params₀, fullRetention]
  ring

-- For a solution of the equation, the feedback investment is nonnegative and no investment
-- gives a larger bracket.
example (P : Measure Ω) (Y₁ : Ω → ℝ) (f : ℝ → ℝ) (hf : IsHJBSolution params₀ P Y₁ f) (u : ℝ)
    (b : FiniteRetention params₀) (hu : 0 ≤ u) :
    0 ≤ feedbackInvestment params₀ f u ∧
      hjbBracket params₀ P Y₁ f u b 0 ≤
        hjbBracket params₀ P Y₁ f u b (feedbackInvestment params₀ f u) :=
  ⟨feedbackInvestment_nonneg hf hu, hjbBracket_le_feedbackInvestment hf hu b 0⟩

end DomainsTest.Economics.Actuarial.InvestmentReinsuranceRuin
