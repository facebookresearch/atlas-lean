/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.InputOutput.TechniqueChoiceUnderUncertainty

/-!
# Tests for technique choice under uncertainty

The share bound is inclusive. Labor alone suffices under the zero technique, and a household
consuming its vector of weights has unit GDP. A deviation cannot earn positive expected
profit at equilibrium prices when profits are discounted by the household.
-/

open WantedExt.Economics.TechniqueChoiceUnderUncertainty MeasureTheory ProbabilityTheory

example {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) : (fun _ : Unit => b) ∈ techniques b := by
  exact ⟨fun _ => hb, by simp⟩

variable {ι : Type*} [Fintype ι] (E : Economy ι)

example (ε : EuclideanSpace ℝ ι) (i : ι) (l : ℝ) :
    E.output ε i 0 (Option.elim' l 0) = Real.exp (ε i) * E.A i 0 * l := by
  simp [Economy.output, MathlibExt.Economics.Producer.cobbDouglas, Fintype.prod_option]

example : E.gdp E.β = 1 := by
  simp [Economy.gdp, MathlibExt.Economics.Producer.cobbDouglas, fun i => (E.β_pos i).ne']

example [DecidableEq ι] {α : Matrix ι ι ℝ} {P C L : EuclideanSpace ℝ ι → ι → ℝ}
    {X : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {Q : EuclideanSpace ℝ ι → ι → ℝ}
    (h : E.IsEquilibrium α P C L X Q) (i : ι) {a : ι → ℝ} (ha : a ∈ techniques (E.cap i)) :
    (∫ ε, E.discountFactor (P ε) (C ε) * Q ε i * (P ε i - E.unitCost ε i a (P ε))
      ∂multivariateGaussian E.μ E.cov) ≤ 0 := by
  obtain ⟨_, _, _, _, _, hstate, hopt⟩ := h
  have hprice (ε) : P ε i = E.unitCost ε i (α i) (P ε) := by
    obtain ⟨_, _, _, _, _, _, hp, _⟩ := (hstate ε).1 i
    exact hp
  simpa only [hprice, sub_self, mul_zero, integral_zero] using (hopt i a ha).2

#print axioms Economy.IsEquilibrium
