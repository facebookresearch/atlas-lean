/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.EffectiveReproductionRatio
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for the effective reproduction ratio

The intervention rates vary with time. At time zero, three positive susceptible
populations give reproduction ratios below, equal to, and above one. At time one,
the changed contact and diagnosis rates give the displayed ratio below one and
a Hurwitz frozen linearization.

Source: B. Tang, N. L. Bragazzi, Q. Li, S. Tang, Y. Xiao and J. Wu,
"An updated estimation of the risk of transmission of the novel coronavirus
(2019-nCov)", Infectious Disease Modelling (2020), Methods,
"Time-dependent dynamic model", https://doi.org/10.1016/j.idm.2020.02.001,
PMCID PMC7029158.
-/

namespace DomainsTest.Biology.Epidemiology.EffectiveReproductionRatio

open scoped Matrix
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix
open WantedExt.Biology.EffectiveReproductionRatioWanted

private theorem initial_ratio (S : ℝ) (hS : 0 ≤ S) :
    R0 (!![0, S / 2, S / 4; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ)
      !![1, 0, 0; -(1 / 2), 3, 0; -(1 / 2), 0, 1] = 5 * S / 24 ∧
      (5 * S / 24 < 1 ↔
        ((!![0, S / 2, S / 4; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) -
          !![1, 0, 0; -(1 / 2), 3, 0; -(1 / 2), 0, 1]).IsHurwitz) := by
  have h := effectiveDailyReproductionRatio
    (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1 1 1 2 1 1 1 1 2 S
    (fun t => Real.exp (-t) + 1)
    (fun t => ((1 / 2) * Real.exp (-t) + 1 / 2)⁻¹)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hS
    (by norm_num) (by norm_num)
    (by intro t ht; norm_num)
    (by intro t ht; norm_num)
    (by intro t ht; positivity)
    (by intro t ht; positivity) 0 (by norm_num)
  convert h using 1 <;> norm_num <;> ring_nf

private theorem subthreshold :
    R0 (!![0, (1) / 2, (1) / 4; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ)
      !![1, 0, 0; -(1 / 2), 3, 0; -(1 / 2), 0, 1] = 5 / 24 ∧
      ((!![0, (1) / 2, (1) / 4; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) -
        !![1, 0, 0; -(1 / 2), 3, 0; -(1 / 2), 0, 1]).IsHurwitz := by
  have h := initial_ratio (1) (by norm_num)
  constructor
  · convert h.1 using 1
    norm_num
  · exact h.2.mp (by norm_num)

private theorem critical :
    R0 (!![0, (24 / 5) / 2, (24 / 5) / 4; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ)
      !![1, 0, 0; -(1 / 2), 3, 0; -(1 / 2), 0, 1] = 1 ∧
      ¬ ((!![0, (24 / 5) / 2, (24 / 5) / 4; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) -
        !![1, 0, 0; -(1 / 2), 3, 0; -(1 / 2), 0, 1]).IsHurwitz := by
  have h := initial_ratio (24 / 5) (by norm_num)
  constructor
  · convert h.1 using 1
    norm_num
  · intro hH
    have := h.2.mpr hH
    norm_num at this

private theorem superthreshold :
    R0 (!![0, (6) / 2, (6) / 4; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ)
      !![1, 0, 0; -(1 / 2), 3, 0; -(1 / 2), 0, 1] = 5 / 4 ∧
      ¬ ((!![0, (6) / 2, (6) / 4; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) -
        !![1, 0, 0; -(1 / 2), 3, 0; -(1 / 2), 0, 1]).IsHurwitz := by
  have h := initial_ratio (6) (by norm_num)
  constructor
  · convert h.1 using 1
    norm_num
  · intro hH
    have := h.2.mpr hH
    norm_num at this

private theorem positive_time_subthreshold :
    let u : ℝ := Real.exp (-1) + 1
    let d : ℝ := ((1 / 2) * Real.exp (-1) + 1 / 2)⁻¹ + 2
    let F : Matrix (Fin 3) (Fin 3) ℝ := !![0, u / 4, u / 8; 0, 0, 0; 0, 0, 0]
    let V : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; -(1 / 2), d, 0; -(1 / 2), 0, 1]
    R0 F V = u / (8 * d) + u / 16 ∧ (F - V).IsHurwitz := by
  dsimp only
  have h := effectiveDailyReproductionRatio
    (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1 1 1 2 1 1 1 1 2 1
    (fun t => Real.exp (-t) + 1)
    (fun t => ((1 / 2) * Real.exp (-t) + 1 / 2)⁻¹)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by intro t ht; norm_num)
    (by intro t ht; norm_num)
    (by intro t ht; positivity)
    (by intro t ht; positivity) 1 (by norm_num)
  let u : ℝ := Real.exp (-1) + 1
  let d : ℝ := ((1 / 2) * Real.exp (-1) + 1 / 2)⁻¹ + 2
  let F : Matrix (Fin 3) (Fin 3) ℝ := !![0, u / 4, u / 8; 0, 0, 0; 0, 0, 0]
  let V : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; -(1 / 2), d, 0; -(1 / 2), 0, 1]
  have hr : R0 F V = u / (8 * d) + u / 16 ∧
      (u / (8 * d) + u / 16 < 1 ↔ (F - V).IsHurwitz) := by
    convert h using 1 <;> norm_num [u, d, F, V, div_eq_mul_inv, mul_inv_rev] <;> ring_nf
  have hu : u < 2 := by
    have he : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    dsimp [u]
    linarith
  have hd : 2 < d := by
    have hp : 0 < ((1 / 2 : ℝ) * Real.exp (-1) + 1 / 2)⁻¹ := by positivity
    dsimp [d]
    linarith
  have hfrac : u / (8 * d) < 1 / 8 := by
    apply (div_lt_iff₀ (by positivity : 0 < 8 * d)).mpr
    nlinarith
  have hratio : u / (8 * d) + u / 16 < 1 := by linarith
  exact ⟨hr.1, hr.2.mp hratio⟩

end DomainsTest.Biology.Epidemiology.EffectiveReproductionRatio
