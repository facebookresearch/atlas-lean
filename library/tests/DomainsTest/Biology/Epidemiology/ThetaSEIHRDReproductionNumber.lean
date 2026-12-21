/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.ThetaSEIHRDReproductionNumber
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the θ-SEIHRD reproduction numbers

Concrete instances cover interior branching fractions and distinct transmission-to-exit ratios,
zero transmission, rank one with zero spectral radius, boundary branching fractions, and
nonuniform controls at a susceptible fraction strictly between zero and one.

Sources: B. Ivorra, M. R. Ferrández, M. Vela-Pérez and A. M. Ramos,
"Mathematical modeling of the spread of the coronavirus disease 2019 (COVID-19) taking
into account the undetected infections. The case of China", Communications in Nonlinear
Science and Numerical Simulation (2020), Section 2, system (3) and "Outputs of the model",
https://doi.org/10.1016/j.cnsns.2020.105303 (PMC copy:
https://pmc.ncbi.nlm.nih.gov/articles/PMC7190554/);
P. van den Driessche and J. Watmough, "Reproduction numbers and sub-threshold endemic
equilibria for compartmental models of disease transmission", Mathematical Biosciences
(2002), https://doi.org/10.1016/S0025-5564(02)00108-6.
-/

namespace DomainsTest.Biology.Epidemiology.ThetaSEIHRDReproductionNumber

open WantedExt.Biology.ThetaSEIHRDReproductionNumberWanted
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

private theorem interior :
    let F := ngmF ![2, 6, 15, 28, 55]
    let V := ngmV (3 / 5) (1 / 5) ![2, 3, 5, 7, 11]
    Matrix.rank (F * V⁻¹) ≤ 1 ∧ Matrix.rank (F * V⁻¹) = 1 ∧ R0 F V = 34 / 5 := by
  have h := R0_eq (3 / 5) (1 / 5) ![2, 6, 15, 28, 55] ![2, 3, 5, 7, 11]
    (by norm_num) (by norm_num)
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
  refine ⟨h.1, h.2.1.mpr ⟨0, by norm_num⟩, ?_⟩
  convert h.2.2.1 using 1; norm_num

private theorem zero_transmission :
    let F := ngmF (fun _ => 0)
    let V := ngmV (3 / 5) (1 / 5) ![2, 3, 5, 7, 11]
    Matrix.rank (F * V⁻¹) = 0 ∧ R0 F V = 0 := by
  have h := R0_eq (3 / 5) (1 / 5) (fun _ => 0) ![2, 3, 5, 7, 11]
    (by norm_num) (by norm_num) (by intro i; norm_num)
    (by intro i; fin_cases i <;> norm_num)
  have hz : ngmF (fun _ => 0) = 0 := by ext i j; simp [ngmF]
  refine ⟨by simp [hz], ?_⟩
  simpa using h.2.2.1

private theorem rank_one_zero_radius :
    let F := ngmF ![0, 0, 0, 0, 55]
    let V := ngmV (3 / 5) 0 ![2, 3, 5, 7, 11]
    Matrix.rank (F * V⁻¹) = 1 ∧ R0 F V = 0 := by
  have h := R0_eq (3 / 5) 0 ![0, 0, 0, 0, 55] ![2, 3, 5, 7, 11]
    (by norm_num) (by norm_num)
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
  refine ⟨h.2.1.mpr ⟨4, by norm_num⟩, ?_⟩
  convert h.2.2.1 using 1; norm_num

private theorem boundary_branching :
    R0 (ngmF ![2, 6, 15, 28, 55]) (ngmV 1 1 ![2, 3, 5, 7, 11]) = 8 ∧
      R0 (ngmF ![2, 6, 15, 28, 55]) (ngmV 0 0 ![2, 3, 5, 7, 11]) = 6 := by
  have h₁ := R0_eq 1 1 ![2, 6, 15, 28, 55] ![2, 3, 5, 7, 11]
    (by norm_num) (by norm_num)
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
  have h₀ := R0_eq 0 0 ![2, 6, 15, 28, 55] ![2, 3, 5, 7, 11]
    (by norm_num) (by norm_num)
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
  constructor
  · convert h₁.2.2.1 using 1; norm_num
  · convert h₀.2.2.1 using 1; norm_num

private theorem nonuniform_controls (t : ℝ) :
    R0 ((75 / 100 : ℝ) • ngmF
      (fun i => (![1 / 2, 1 / 3, 1 / 4, 1 / 5, 1 / 6] : Fin 5 → ℝ) i *
        (![2, 6, 15, 28, 55] : Fin 5 → ℝ) i))
      (ngmV (3 / 5) (1 / 5) ![2, 3, 5, 7, 11]) = 293 / 200 := by
  have h := R0_eq (3 / 5) (1 / 5) ![2, 6, 15, 28, 55] ![2, 3, 5, 7, 11]
    (by norm_num) (by norm_num)
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
  have heff := h.2.2.2 100 (fun _ => 75)
    (fun _ => ![1 / 2, 1 / 3, 1 / 4, 1 / 5, 1 / 6])
    (by norm_num) (by intro s; norm_num)
    (by intro s i; fin_cases i <;> norm_num) t
  convert heff using 1; norm_num

end DomainsTest.Biology.Epidemiology.ThetaSEIHRDReproductionNumber
