/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ExteriorCircleEstimate
import Mathlib.Analysis.Calculus.FDeriv.Prod

open scoped Real

-- Dimension two, p = (1, 1), F(z,w) = w and r = (0,k). The geometric bound includes k = 0;
-- the direction is exactly (0,1) for every positive k.
example (E : Set (Fin 1 → ℂ)) (hE : IsCompact E) (hT : ∀ z ∈ E, ‖z 0‖ = 1) :
    let J (k : ℕ) := ((2 * π * Complex.I) ^ 2)⁻¹ * torusIntegral
      (E.indicator fun z ↦ (z 0)⁻¹ * ∮ w in C(0, 2), w * (w ^ (k + 1))⁻¹) 0 (fun _ ↦ 1)
    (∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, ‖J k‖ ≤ M * (1 / 2) ^ k) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 0 < k → ‖J k‖ ≤ C * Real.exp (-c * k) := by
  intro J
  obtain ⟨⟨M, hM, hbound⟩, U, _, hρ, _, c, C, hc, hC, hdecay⟩ :=
    MultivariateLaurent.exterior_circle_estimate (n := 0) (fun _ ↦ 1) (fun _ ↦ one_ne_zero)
      E hE (fun z hz j ↦ by fin_cases j; simpa using hT z hz) 2 (by simp)
      Prod.snd Set.univ isOpen_univ (Set.subset_univ _) differentiableOn_snd ![0, 1]
      (by simp [Fin.sum_univ_two]) (by simp [Fin.last])
  refine ⟨⟨M, hM, fun k ↦ ?_⟩, c, C, hc, hC, fun k hk ↦ ?_⟩
  · simpa [J, Fin.prod_univ_one, Fin.last] using hbound ![0, k]
  · have hne : ![0, k] ≠ (0 : Fin 2 → ℕ) := fun h ↦ hk.ne' (congrFun h 1)
    have hdir : (fun j ↦ (![0, k] j : ℝ) / ∑ i, (![0, k] i : ℝ)) = ![0, 1] := by
      funext j
      fin_cases j <;> simp [Fin.sum_univ_two, hk.ne']
    simpa [J, Fin.prod_univ_one, Fin.sum_univ_two, Fin.last] using
      hdecay ![0, k] hne (by rw [hdir]; exact hρ)

#print axioms MultivariateLaurent.exterior_circle_estimate
