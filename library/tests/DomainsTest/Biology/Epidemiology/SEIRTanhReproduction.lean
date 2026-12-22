/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SEIRTanhReproduction

/-!
# Tests of the SEIR model with a hyperbolic-tangent reproduction number

An intervention taking the reproduction number from `4` to `1` around day `10` over a
transition time of two days has midpoint value `5 / 2`, slope `-3 / 4` there, stays in
`[1, 4]`, decreases strictly and has the two reproduction numbers as its limits. With equal
reproduction numbers the ansatz is constant and the model is the closed SEIR model, which has
a solution on the simplex conserving the population.

Source: K. Linka, M. Peirlinck and E. Kuhl, "The reproduction number of COVID-19 and its
correlation with public health interventions", Computational Mechanics (2020), Methods
("Epidemiology modeling") and Appendix, Eqs. (18)–(22),
https://doi.org/10.1007/s00466-020-01880-8.
-/

namespace DomainsTest.Biology.Epidemiology.SEIRTanhReproduction

open Filter Domains.Biology.Epidemiology.SEIRTanhReproduction
open scoped Topology

private theorem midpoint_value : reproductionNumber 4 1 10 2 10 = 5 / 2 := by
  rw [reproductionNumber_tStar]
  norm_num

private theorem slope_at_adaptation_time : deriv (reproductionNumber 4 1 10 2) 10 = -(3 / 4) := by
  rw [deriv_reproductionNumber_tStar]
  norm_num

private theorem between_the_two_values (t : ℝ) :
    reproductionNumber 4 1 10 2 t ∈ Set.Icc (1 : ℝ) 4 :=
  reproductionNumber_mem_Icc (by norm_num) t

private theorem decreases : StrictAnti (reproductionNumber 4 1 10 2) :=
  strictAnti_reproductionNumber (by norm_num) (by norm_num)

private theorem limits :
    Tendsto (reproductionNumber 4 1 10 2) atBot (𝓝 4) ∧
      Tendsto (reproductionNumber 4 1 10 2) atTop (𝓝 1) :=
  ⟨tendsto_reproductionNumber_atBot (by norm_num),
    tendsto_reproductionNumber_atTop (by norm_num)⟩

private theorem constant_ansatz (R₀ tStar T t : ℝ) : reproductionNumber R₀ R₀ tStar T t = R₀ := by
  simp [reproductionNumber]

/-- With equal reproduction numbers the driven model is the closed SEIR model with transmission
rate `R₀ γ`, which has a solution on the simplex; the population is conserved along it. -/
private theorem solution_of_constant_ansatz :
    ∃ S E I Rec : ℝ → ℝ, IsSolution (reproductionNumber 2 2 0 1) 1 1 1 S E I Rec ∧
      S 0 = 9 / 10 ∧ E 0 = 1 / 10 ∧ I 0 = 0 ∧ Rec 0 = 0 ∧
      ∀ t : ℝ, 0 ≤ t → S t + E t + I t + Rec t = 1 := by
  obtain ⟨S, E, I, Rec, hsol, hS, hE, hI, hRec, -⟩ :=
    MathlibExt.Biology.Epidemiology.SEIR.exists_isSolution_simplex (β := 2) (σ := 1) (γ := 1)
      (N := 1) (S₀ := 9 / 10) (E₀ := 1 / 10) (I₀ := 0) (R₀ := 0) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hconst : reproductionNumber 2 2 0 1 = fun _ : ℝ => (2 : ℝ) :=
    funext fun t => constant_ansatz 2 0 1 t
  have hdriven : IsSolution (reproductionNumber 2 2 0 1) 1 1 1 S E I Rec := by
    rw [hconst]
    exact isSolution_const_iff.2 (by simpa using hsol)
  refine ⟨S, E, I, Rec, hdriven, hS, hE, hI, hRec, fun t ht => ?_⟩
  rw [hdriven.total_eq ht, hS, hE, hI, hRec]
  norm_num

end DomainsTest.Biology.Epidemiology.SEIRTanhReproduction
