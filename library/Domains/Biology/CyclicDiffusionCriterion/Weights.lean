/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.Weighted
import Domains.Biology.Ecology.RockPaperScissors

/-!
# Balancing the three axis scores

The row sums of the adjugate of the off-diagonal rate matrix give positive polynomial
weights. Each axis then has score equal to the signed product sum, without a division or
a distinction between the two signs.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted

open MeasureTheory ProbabilityTheory Matrix Domains.Biology.Ecology.RockPaperScissors

/-- For type (a) there are strictly positive weights for which every axis probability has
score equal to `dichotomyProd`, by `restWeight_pos` and `rpsMatrix_mulVec_restWeight`. -/
public theorem balanced {d : KolmogorovData} {P : Kernel State Trajectory}
    {μ : Fin 3 → ProbabilityMeasure State} (h : IsRockPaperScissorsTypeA d P μ) :
    ∃ w : Ambient, (∀ i, 0 < w i) ∧ ∀ i, score d w (μ i) = dichotomyProd d μ := by
  let a := ![-invasionRate d (μ 2) 0, -invasionRate d (μ 0) 1, -invasionRate d (μ 1) 2]
  let b := ![invasionRate d (μ 1) 0, invasionRate d (μ 2) 1, invasionRate d (μ 0) 2]
  obtain ⟨h₀, h₁, h₂⟩ := h.reverse_negative
  obtain ⟨h₃, h₄, h₅⟩ := h.forward_positive
  have ha : ∀ i, 0 < a i := by intro i; fin_cases i <;> simp [a, h₀, h₁, h₂]
  have hb : ∀ i, 0 < b i := by intro i; fin_cases i <;> simp [b, h₃, h₄, h₅]
  refine ⟨restWeight a b, restWeight_pos ha hb, fun i => ?_⟩
  have eq : score d (restWeight a b) (μ i) = (rpsMatrix a b *ᵥ restWeight a b) i := by
    rw [rpsMatrix_mulVec]
    fin_cases i <;> simp [score, Fin.sum_univ_three, h.resident_zero, a, b] <;> ring
  rw [eq, rpsMatrix_mulVec_restWeight]
  simp [a, b, dichotomyProd]

end WantedExt.Biology.StochasticRockPaperScissorsWanted
