/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.PixtonWeightingPolynomiality
import Mathlib.Tactic.FinCases

/-!
# Polynomiality for two parallel edges

The two vertices carry opposite nonzero leg weights and are joined by two edges. The first
Betti number is one, and both edge factors have positive exponents.
-/

namespace MathlibExtTest.AlgebraicGeometry.PixtonWeightingPolynomiality

open MathlibExt.AlgebraicGeometry.UniversalCurveStability
open MathlibExt.AlgebraicGeometry.PixtonWeightings
open WantedExt.AlgebraicGeometry.PixtonWeightingPolynomiality

private def parallelGraph : StableGraph 1 2 where
  vertices := 2
  nonempty := by decide
  edges := 2
  endpoint _ h := h
  genus _ := 0
  marking := id
  connected i j := by
    fin_cases i <;> fin_cases j
    · exact .refl
    · exact .single ⟨0, by simp, Or.inl ⟨rfl, rfl⟩⟩
    · exact .single ⟨0, by simp, Or.inr ⟨rfl, rfl⟩⟩
    · exact .refl
  totalGenus := by simp
  stable v := by fin_cases v <;> decide

private def legs (i : Fin 2) : ℤ := if i = 0 then 2 else -2

example : firstBetti parallelGraph = 1 := rfl

example : ∃! p : Polynomial ℚ, ∃ N : ℕ, 0 < N ∧
    ∀ (r : ℕ) (hr : 0 < r), N ≤ r →
      normalizedSum parallelGraph legs (fun _ ↦ 1) r hr = p.eval (r : ℚ) := by
  have hlegs : ∑ i, legs i = 0 := by simp [Fin.sum_univ_two, legs]
  obtain ⟨p, N, hN, hp⟩ := pixton_polynomiality 1 2 parallelGraph legs hlegs (fun _ ↦ 1)
  refine ⟨p, ⟨N, hN, hp⟩, fun q ⟨M, hM, hq⟩ ↦ ?_⟩
  apply eventualPolynomial_unique q p (max N M)
  intro r hr
  have hrN := (le_max_left N M).trans hr
  have hrM := (le_max_right N M).trans hr
  exact (hq r (hM.trans_le hrM) hrM).symm.trans (hp r (hN.trans_le hrN) hrN)

end MathlibExtTest.AlgebraicGeometry.PixtonWeightingPolynomiality
