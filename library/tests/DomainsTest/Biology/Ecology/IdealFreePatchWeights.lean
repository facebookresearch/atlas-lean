/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.IdealFreePatchWeights
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Ideal free weights at different total abundances -/

namespace DomainsTest.Biology.Ecology.IdealFreePatchWeights

open Domains.Biology.Ecology.NoisyPatchSelection
open Domains.Biology.Ecology.IdealFreeDistribution

private noncomputable def landscape : NoisyPatchModel (Fin 2) :=
  ⟨![4, 1], ![2, 1], 0⟩

-- The carrying capacities are two and one. At total abundance three the weights
-- are proportional to these capacities, even with unequal competition strengths.
example (p : Fin 2 → ℝ) :
    IsIFD 3 (fun i x => landscape.μ i - landscape.κ i * x) p ↔ p = ![2 / 3, 1 / 3] := by
  have hw := (idealFree_weights_and_noise_comparison.1 landscape
    (by
      intro i
      fin_cases i <;> norm_num [landscape]) ⟨0, by norm_num [landscape]⟩).2 p
  have hm : (∑ i, max (landscape.μ i) 0 / landscape.κ i) = 3 := by
    norm_num [landscape, Fin.sum_univ_two]
  rw [hm] at hw
  rw [hw, funext_iff]
  apply forall_congr'
  intro i
  fin_cases i <;> norm_num [landscape]

-- At lower abundance, even a patch with positive intrinsic growth can be empty.
example : IsIFD 1 (fun i x => landscape.μ i - landscape.κ i * x) ![1, 0] ∧
    (![1, 0] : Fin 2 → ℝ) ≠ ![2 / 3, 1 / 3] := by
  constructor
  · refine ⟨⟨?_, by norm_num [Fin.sum_univ_two]⟩, 2, ?_⟩
    · intro i
      fin_cases i <;> norm_num
    · intro i
      fin_cases i <;> norm_num [landscape]
  · intro h
    have := congrFun h 1
    norm_num at this

-- The two strategies on the noisy witness differ on a negative-growth patch.
example : ∃ (L : NoisyPatchModel (Fin 2)) (α p : Fin 2 → ℝ), L.IsESS α ∧
    IsIFD (∑ i, max (L.μ i) 0 / L.κ i) (fun i x => L.μ i - L.κ i * x) p ∧
    α ≠ p := by
  obtain ⟨L, _, _, _, α, p, hα, hp, i, _, hi, hpos⟩ :=
    idealFree_weights_and_noise_comparison.2
  exact ⟨L, α, p, hα, hp, fun h => hpos.ne' ((congrFun h i).trans hi)⟩

end DomainsTest.Biology.Ecology.IdealFreePatchWeights
