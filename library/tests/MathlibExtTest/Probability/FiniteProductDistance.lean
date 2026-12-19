/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import MathlibExt.Probability.FiniteProductDistance
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open MathlibExt.Probability.MarkovMixing (tvDist tvDist_eq_sum_abs_sub_div_two)
open MathlibExt.Probability.FiniteStatisticalDistance

private def mass (w : ℝ) (i : Fin 2) : ℝ := if i = 0 then w else 1 - w

private theorem mass_nonneg {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) (i : Fin 2) :
    0 ≤ mass w i := by
  unfold mass
  split
  · exact h₀
  · exact sub_nonneg.mpr h₁

private theorem sum_mass (w : ℝ) : ∑ i, mass w i = 1 := by
  simp [mass, Fin.sum_univ_two]

-- The product of no factors is independent of the chosen coordinate laws.
example : tvDist (productMass (fun (_ : Fin 0) => mass 0))
    (productMass (fun (_ : Fin 0) => mass 1)) ≤ 0 := by
  simpa using tvDist_productMass_const_le 0 (mass 0) (mass 1)
    (mass_nonneg le_rfl zero_le_one) (sum_mass 0)
    (mass_nonneg zero_le_one le_rfl) (sum_mass 1)

-- The overlap bound for two oppositely biased draws gives 3/4, versus 1 from the sum bound.
example : tvDist (productMass (fun (_ : Fin 2) => mass (3 / 4)))
    (productMass (fun (_ : Fin 2) => mass (1 / 4))) ≤ 3 / 4 := by
  have h := tvDist_productMass_le_one_sub_prod (fun (_ : Fin 2) => mass (3 / 4))
    (fun (_ : Fin 2) => mass (1 / 4))
    (fun _ => mass_nonneg (by norm_num) (by norm_num)) (fun _ => sum_mass _)
    (fun _ => mass_nonneg (by norm_num) (by norm_num)) (fun _ => sum_mass _)
  have hdist : tvDist (mass (3 / 4)) (mass (1 / 4)) = 1 / 2 := by
    norm_num [tvDist_eq_sum_abs_sub_div_two, Fin.sum_univ_two, mass]
  rw [hdist, Fin.prod_univ_two] at h
  norm_num at h
  exact h

private def pointMass (i : Fin 2) : Fin 2 → ℝ := mass (if i = 0 then 1 else 0)

-- The two conditional distances are 1 and 0, with unequal sample weights.
example : tvDist (sharedMass (mass (1 / 3)) pointMass)
    (sharedMass (mass (1 / 3)) fun _ => mass 0) ^ 2 ≤ 1 / 3 := by
  calc
    _ ≤ ∑ i, mass (1 / 3) i * tvDist (pointMass i) (mass 0) ^ 2 :=
      tvDist_sharedMass_sq_le (mass_nonneg (by norm_num) (by norm_num)) (sum_mass _)
        pointMass (fun _ => mass 0)
    _ = _ := by
      norm_num [Fin.sum_univ_two, tvDist_eq_sum_abs_sub_div_two, pointMass, mass]

-- Apply the mixture projection of the bundle with two distinct positive mixture weights
-- and a target that differs from both component laws.
example : tvDist (mixtureMass (mass (1 / 3)) pointMass) (mass (1 / 4)) ≤ 5 / 12 := by
  obtain ⟨_, _, _, _, hMixture, _, _⟩ :=
    tvDist_products_and_shared_samples (ι := Fin 2) (σ := Fin 2) (α := Fin 2)
      (A := fun _ => Fin 2)
  have hpoint (i a : Fin 2) : 0 ≤ pointMass i a := by
    unfold pointMass
    split <;> exact mass_nonneg (by norm_num) (by norm_num) a
  calc
    _ ≤ ∑ i, mass (1 / 3) i * tvDist (pointMass i) (mass (1 / 4)) :=
      hMixture _ _ _ (mass_nonneg (by norm_num) (by norm_num)) (sum_mass _) hpoint
        (fun _ => sum_mass _) (mass_nonneg (by norm_num) (by norm_num)) (sum_mass _)
    _ = _ := by
      norm_num [Fin.sum_univ_two, tvDist_eq_sum_abs_sub_div_two, pointMass, mass]

-- Marginalizing equally weighted point masses gives their uniform midpoint.
example : tvDist (mixtureMass (mass (1 / 2)) pointMass) (mass (1 / 2)) = 0 := by
  have h : mixtureMass (mass (1 / 2)) pointMass = mass (1 / 2) := by
    funext j
    fin_cases j <;> norm_num [mixtureMass, pointMass, mass, Fin.sum_univ_two]
  rw [h]
  simp
