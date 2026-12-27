/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.NetworkSIVS

/-! # Tests for the network SIVS model -/

-- On one degree class: explicit values of `R₀` and `R₁`, the threshold theorem's consequences
-- for parameters with `R₁ ≤ 1 < R₀` (a unique endemic equilibrium) and with `R₀ ≤ 1` (none),
-- the stability of the disease-free equilibrium, and the backward-bifurcation statement.

namespace DomainsTest.Biology.Epidemiology.NetworkSIVS

open Domains.Biology.Epidemiology.NetworkSIVS
open MathlibExt.Analysis.ODE (IsLocallyExponentiallyStable)
open WantedExt.Biology.Epidemiology.AwarenessSISThresholdWanted (meanDegree)

/-- One degree class with `β_S = 2`, `β_V = 1`, `φ₁ = φ = γ = 1`. -/
noncomputable def P₁ : Params 1 :=
  ⟨fun _ => 1, fun _ => 2, fun _ => 1, fun _ => 1, 1, 1, fun _ => zero_le_one, by simp,
    fun _ => one_pos, fun _ => by norm_num, fun _ => zero_le_one, one_pos, one_pos⟩

/-- `R₀ = (φ β_S + φ₁ β_V) / (γ (φ₁ + φ)) = 3 / 2`. -/
example : P₁.reproductionNumber = 3 / 2 := by
  norm_num [Params.reproductionNumber_eq, meanDegree, P₁]

/-- `R₁ = γ φ₁ β_V (β_S - β_V) / (φ β_S + φ₁ β_V)² = 1 / 9`. -/
example : P₁.R1 0 = 1 / 9 := by
  norm_num [Params.R1_eq, P₁]

/-- With `R₁ ≤ 1 < R₀` there is exactly one endemic equilibrium. -/
example : ∃! x, P₁.IsEndemicEquilibrium x := by
  refine P₁.threshold.2.2.2.2.2.2.2.2.1 (fun k => ?_) ?_
  · fin_cases k
    norm_num [Params.R1_eq, P₁]
  · norm_num [Params.reproductionNumber_eq, meanDegree, P₁]

/-- Raising the recovery rate to `γ = 2` gives `R₀ = 3 / 4 ≤ 1`: no endemic equilibrium, and the
disease-free equilibrium is locally exponentially stable. -/
example :
    let P₂ : Params 1 := ⟨fun _ => 1, fun _ => 2, fun _ => 1, fun _ => 1, 1, 2,
      fun _ => zero_le_one, by simp, fun _ => one_pos, fun _ => by norm_num, fun _ => zero_le_one,
      one_pos, two_pos⟩
    (∀ x, ¬ P₂.IsEndemicEquilibrium x) ∧ IsLocallyExponentiallyStable P₂.field P₂.diseaseFree := by
  intro P₂
  have hR : P₂.reproductionNumber = 3 / 4 := by
    norm_num [Params.reproductionNumber_eq, meanDegree, P₂]
  have h := P₂.threshold
  refine ⟨h.2.2.2.2.2.2.2.2.2 (fun k => ?_) (by rw [hR]; norm_num), h.2.2.2.2.1 (by
    rw [hR]; norm_num)⟩
  fin_cases k
  norm_num [Params.R1_eq, P₂]

/-- The disease-free equilibrium is an equilibrium with `S = φ / (φ₁ + φ) = 1 / 2`. -/
example : P₁.field P₁.diseaseFree = 0 ∧ 1 - P₁.diseaseFree (.inl 0) - P₁.diseaseFree (.inr 0) =
    1 / 2 := by
  obtain ⟨-, h0, hS, -⟩ := P₁.threshold
  refine ⟨h0, ?_⟩
  rw [hS]
  norm_num [P₁]

/-- Some parameters with `R₁(k) > 1` and `R₀ < 1` have two endemic equilibria. -/
example : ∃ (n : ℕ) (P : Params n), (∃ k, 1 < P.R1 k) ∧ P.reproductionNumber < 1 ∧
    ∃ x y, x ≠ y ∧ P.IsEndemicEquilibrium x ∧ P.IsEndemicEquilibrium y :=
  exists_two_isEndemicEquilibrium

end DomainsTest.Biology.Epidemiology.NetworkSIVS
