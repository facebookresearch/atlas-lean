/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.RibosomeFlowUniversality

open MeasureTheory ProbabilityTheory Filter Topology
open WantedExt.Biology.RibosomeFlowUniversalityWanted

section

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ∀ᵐ x ∂μ, 1 ≤ x)
    (L : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (L i)) (hl : ∀ i, HasLaw (L i) μ P)
    (hi : iIndepFun L P)

include h hm hl hi

example : ∀ᵐ ω ∂P, Tendsto (fun n => ribosomePerronRoot (fun i => L i ω) n *
    ribosomeProductionRate (fun i => L i ω) n) atTop
    (𝓝 (2 * invSqrtEssSup μ * (2 * invSqrtEssSup μ) ^ (-2 : ℤ))) := by
  obtain ⟨a, b, _⟩ := ribosome_flow_universality P μ 1 one_pos h L hm hl hi
  filter_upwards [a, b] with ω ha hb using ha.mul hb

example : 0 < μ.real {x | (essInf (fun y : ℝ => y) μ) ^ (-(1 / 2) : ℝ) - 1 / 4 ≤
    x ^ (-(1 / 2) : ℝ)} ∧ essSupLevelProb μ (1 / 4) ≤ 1 := by
  obtain ⟨_, _, e, p, _⟩ := ribosome_flow_universality P μ 1 one_pos h L hm hl hi
  rw [← e]
  exact p _ (by norm_num)

example : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i : ℕ in atTop,
    1 - Real.exp (-2 *
      essSupLevelProb μ (1 / (i + 1 : ℝ)) ^ (i + 1)) ≤
    P.real {ω | (2 * invSqrtEssSup μ) ^ (-2 : ℤ) ≤
      ribosomeProductionRate (fun j => L j ω) (2 * i + 3) ∧
      ribosomeProductionRate (fun j => L j ω) (2 * i + 3) ≤
        (2 * invSqrtEssSup μ) ^ (-2 : ℤ) *
          (1 + C * (1 / (i + 1 : ℝ) + ((i + 1 : ℕ) : ℝ) ^ (-2 : ℤ)))} := by
  have hbound := (ribosome_flow_universality P μ 1 one_pos h L hm hl hi).2.2.2.2
    (fun i => 2 * i + 3) (fun i => i + 1) (fun i => 1 / (i + 1 : ℝ))
    (by intro a b hab; dsimp; omega) (strictMono_nat_of_lt_succ fun _ => Nat.lt_succ_self _)
    (fun _ => Nat.succ_pos _) (by intro i; omega)
    (fun a b hab => one_div_le_one_div_of_le (by positivity) (by gcongr))
    (fun _ => by positivity) tendsto_one_div_add_atTop_nhds_zero_nat
  have hdiv (i : ℕ) : (2 * i + 3 - 1) / (i + 1) = 2 := by
    rw [show 2 * i + 3 - 1 = 2 * (i + 1) by omega, Nat.mul_div_cancel _ (Nat.succ_pos _)]
  simpa only [hdiv, Nat.cast_ofNat] using hbound

end
