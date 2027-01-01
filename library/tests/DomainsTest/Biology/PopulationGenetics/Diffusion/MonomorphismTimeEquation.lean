/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Diffusion.MonomorphismTimeEquation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # The neutral backward equation on a face and at fixation -/

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.MonomorphismTimeEquation

open Convexity MathlibExt.Biology.PopulationGenetics.Diffusion

-- Two alleles are present on this edge of the three-allele simplex.
example :
    neutralSimplexGenerator monomorphismTime ![1 / 2, 1 / 2, 0] = -1 ∧
      neutralSimplexGenerator (monomorphismTerm 2) ![1 / 2, 1 / 2, 0] = 0 := by
  have h : ![1 / 2, 1 / 2, 0] ∈ Set.range
      (fun x : StdSimplex ℝ (Fin 3) => ⇑x.weights) := by
    rw [StdSimplex.range_toFun_comp_weights]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro i
      fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_succ]
  obtain ⟨x, hx⟩ := h
  change ⇑x.weights = ![1 / 2, 1 / 2, 0] at hx
  have hlt : ∀ i, x.weights i < 1 := by
    rw [hx]
    intro i
    fin_cases i <;> norm_num
  have he := monomorphismTime_equation (by decide) x hlt
  rw [hx] at he
  exact ⟨he.2, by simpa using he.1 2⟩

example : monomorphismTime (StdSimplex.single (R := ℝ) (1 : Fin 3)).weights = 0 :=
  (monomorphismTime_regularity 3).2.2.2.2.2 1

example : monomorphismTime ![1 / 3, 1 - 1 / 3] = meanAbsorptionTime (1 / 3) :=
  monomorphismTime_two _

-- In a two-allele population the one-dimensional equation is recovered as well.
example : generator 0 (fun p => monomorphismTime ![p, 1 - p]) (1 / 2) = -1 := by
  simp_rw [monomorphismTime_two]
  exact generator_meanAbsorptionTime (by constructor <;> norm_num)

end DomainsTest.Biology.PopulationGenetics.Diffusion.MonomorphismTimeEquation
