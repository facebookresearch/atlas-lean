/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.LimitingFactorConsumerGrowth
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-! # Tests for consumer growth through shared limiting factors -/

open Matrix
open Domains.Biology.Ecology.LimitingFactorConsumerGrowth

namespace DomainsTest.Biology.Ecology.LimitingFactorConsumerGrowth

-- Each consumer grows at its density times its per capita rate.
example {n k : ℕ} (g : Fin n → (Fin k → ℝ) → ℝ) (x : Fin n → ℝ) (R : Fin k → ℝ) (i : Fin n) :
    consumerGrowthField g x R i = x i * g i R := rfl

-- An absent consumer stays absent: the component vanishes at zero densities.
example {n k : ℕ} (g : Fin n → (Fin k → ℝ) → ℝ) (R : Fin k → ℝ) :
    consumerGrowthField g 0 R = 0 := by
  funext i
  simp [consumerGrowthField]

-- The affine rate of consumer `i` is row `i` of `B` dotted with the factor levels, minus `m_i`.
example {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (m : Fin n → ℝ) (R : Fin k → ℝ) (i : Fin n) :
    affineGrowthRates B m i R = ∑ j, B i j * R j - m i := rfl

-- Without limiting factors (`k = 0`) the empty dot product is `0`, so each affine rate is `-m_i`
-- and each consumer declines at the rate `m_i`.
example {n : ℕ} (B : Matrix (Fin n) (Fin 0) ℝ) (m x : Fin n → ℝ) (R : Fin 0 → ℝ) :
    affineGrowthRates B m = (fun i _ => -m i) ∧
      consumerGrowthField (affineGrowthRates B m) x R = fun i => -(x i * m i) := by
  refine ⟨?_, ?_⟩
  · funext i R
    simp [affineGrowthRates]
  · funext i
    simp [consumerGrowthField, affineGrowthRates]

-- Two consumers on one factor: `B = (1, 2)ᵀ`, `m = (1, 1)`, densities `(3, 4)` and level `R = 2`
-- give the per capita rates `(1, 3)` and the component `(3, 12)`.
example : affineGrowthRates !![(1 : ℝ); 2] ![1, 1] 0 ![2] = 1 ∧
    affineGrowthRates !![(1 : ℝ); 2] ![1, 1] 1 ![2] = 3 ∧
    consumerGrowthField (affineGrowthRates !![(1 : ℝ); 2] ![1, 1]) ![3, 4] ![2] = ![3, 12] := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [affineGrowthRates, dotProduct]
  · norm_num [affineGrowthRates, dotProduct]
  · funext i
    fin_cases i <;> norm_num [consumerGrowthField, affineGrowthRates, dotProduct]

end DomainsTest.Biology.Ecology.LimitingFactorConsumerGrowth
