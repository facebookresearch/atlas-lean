/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.AsymmetricImmunityTwoStrain
import Mathlib.Tactic.NormNum

/-! # Tests for the two-strain model with asymmetric temporary immunity

With unit population, transmission rates `4`, unit recovery and waning rates and no
cross-protection, all four threshold numbers exceed `1` (`𝓡₁ = 𝓡₂ = 4`, `𝓡₁₂ = 𝓡₂₁ = 5/2`), so
there is exactly one coexistence state. With full cross-protection and equal reproduction
numbers, `𝓡₁₂ = 1` and there is none.
-/

public section

namespace DomainsTest.Biology.Epidemiology.AsymmetricImmunityTwoStrain

open Domains.Biology.Epidemiology.AsymmetricImmunityTwoStrain

/-- Unit population, transmission rates `4`, unit recovery and waning rates, no
cross-protection. -/
noncomputable def P₀ : Params := ⟨1, 4, 4, 1, 1, 1, 1, 0⟩

/-- `P₀` has exactly one coexistence state. -/
example : (∃ x, P₀.IsCoexistence x) ∧ ∀ x y, P₀.IsCoexistence x → P₀.IsCoexistence y → x = y := by
  obtain ⟨hiff, huniq⟩ := P₀.coexistence_iff (by norm_num [P₀]) (by norm_num [P₀])
    (by norm_num [P₀]) (by norm_num [P₀]) (by norm_num [P₀]) (by norm_num [P₀])
    (by norm_num [P₀]) (by norm_num [P₀]) (by norm_num [P₀])
  refine ⟨hiff.2 ?_, huniq⟩
  norm_num [P₀, Params.reproduction₁_eq, Params.reproduction₂_eq, Params.invasion₁₂_eq,
    Params.invasion₂₁_eq]

/-- With full cross-protection and equal reproduction numbers, the strains cannot coexist. -/
example : ¬ ∃ x, (⟨1, 4, 4, 1, 1, 1, 1, 1⟩ : Params).IsCoexistence x := by
  rw [((⟨1, 4, 4, 1, 1, 1, 1, 1⟩ : Params).coexistence_iff (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1]
  norm_num [Params.reproduction₁_eq, Params.reproduction₂_eq, Params.invasion₁₂_eq,
    Params.invasion₂₁_eq]

/-- For `P₀`, the invasion number of strain 2 decreases from `𝓡₂ = 4` towards `𝓡₂/𝓡₁ = 1` as
the waning rate of strain 1 grows. -/
example : StrictAntiOn (fun σ => ({P₀ with σ₁ := σ} : Params).invasion₂₁) (Set.Ici 0) :=
  ((P₀.invasion_monotone (by norm_num [P₀]) (by norm_num [P₀]) (by norm_num [P₀])
    (by norm_num [P₀]) (by norm_num [P₀])).1
    (by norm_num [P₀, Params.reproduction₁_eq])).1

end DomainsTest.Biology.Epidemiology.AsymmetricImmunityTwoStrain
