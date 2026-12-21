/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biochemistry.FluctuatingCatalyticRate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests of the steady-state substrate mean under a fluctuating catalytic rate -/

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal
open WantedExt.Biology.FluctuatingCatalyticRateWanted

-- The limit of the mean substrate exists and lies between the fast and slow limits.
example {ι Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (γ : ι → ℝ) (hγ : ∀ i, 0 < γ i) (Q : Matrix ι ι ℝ) (hQ : IsRateMatrix Q)
    (hirr : Q.IsIndecomposable) (π : ι → ℝ) (hπ : ∀ i, 0 ≤ π i) (hπsum : ∑ i, π i = 1)
    (hπQ : π ᵥ* Q = 0) (X : ℝ≥0 → Ω → ι) (hX : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hXlaw : P.map (fun ω => fun t => X t ω) = ctmcPathMeasure hQ π) (k_in : ℝ)
    (hk_in : 0 ≤ k_in) (S₀ : Ω → ℝ) (hS₀ : Integrable S₀ P) (hS₀nonneg : ∀ᵐ ω ∂P, 0 ≤ S₀ ω)
    (c : ℝ≥0) :
    ∃ m, Tendsto (expectedSubstrate P γ X k_in S₀ c) atTop (nhds m) ∧
      k_in / (∑ i, π i * γ i) ≤ m ∧ m ≤ k_in * ∑ i, π i / γ i := by
  obtain ⟨m, h, -, -, -, hb⟩ := steady_state_substrate_mean P γ hγ Q hQ hirr π hπ hπsum hπQ X
    hX hXlaw k_in hk_in S₀ hS₀ hS₀nonneg
  exact ⟨m c, (h c).2.2.1, hb c⟩

-- Two states with rates `γ = (1, 2)`, switching rate `1` and speed `c = 1`:
-- `(diag γ - Q) v = 1` has the solution `v = (4/5, 3/5)`.
example : (diagonal ![1, 2] - (1 : ℝ) • !![-1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
    ![4 / 5, 3 / 5] = 1 := by
  ext i
  fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]

-- With `π = (1/2, 1/2)`, the mean `π ⬝ v = 7/10` lies between `1 / E_π[γ] = 2/3` and
-- `E_π[1/γ] = 3/4`.
example : (1 : ℝ) / (1 / 2 * 1 + 1 / 2 * 2) ≤ 1 / 2 * (4 / 5) + 1 / 2 * (3 / 5) ∧
    1 / 2 * (4 / 5) + 1 / 2 * (3 / 5) ≤ (1 / 2 / 1 + 1 / 2 / 2 : ℝ) := by
  norm_num
