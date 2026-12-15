/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.DirichletSubset
import MathlibExt.Probability.Distributions.BetaMoments

/-!
# Tests for sums of blocks of coordinates of a Dirichlet vector
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Polynomial

namespace MathlibExtTest.Probability.Distributions.DirichletSubset

/-- Under the flat Dirichlet law on the triangle, `θ₀ + θ₁` has the law `Beta(2, 1)`. -/
example : (dirichletMeasure fun _ : Fin 3 ↦ (1 : ℝ)).map
    (fun θ ↦ ∑ j ∈ ({0, 1} : Finset (Fin 3)), θ j) = betaMeasure 2 1 := by
  rw [map_sum_dirichletMeasure_one (by decide) (by decide),
    show ({0, 1} : Finset (Fin 3)).card = 2 from rfl]
  norm_num

/-- A single coordinate of the flat Dirichlet law on `ℝ²` is uniform: `Beta(1, 1)`. -/
example : (dirichletMeasure fun _ : Fin 2 ↦ (1 : ℝ)).map
    (fun θ ↦ ∑ j ∈ ({1} : Finset (Fin 2)), θ j) = betaMeasure 1 1 := by
  rw [map_sum_dirichletMeasure_one (by decide) (by decide), Finset.card_singleton]
  norm_num

/-- With unequal parameters: the first coordinate of `Dir(2, 3, 4)` has the law `Beta(2, 7)`,
the second parameter collecting the two other coordinates. -/
example : (dirichletMeasure ![2, 3, 4]).map (fun θ ↦ ∑ j ∈ ({0} : Finset (Fin 3)), θ j) =
    betaMeasure 2 7 := by
  rw [map_sum_dirichletMeasure (fun i ↦ by fin_cases i <;> norm_num) (by decide) (by decide),
    show ({0} : Finset (Fin 3))ᶜ = {1, 2} by decide]
  congr 1
  · simp
  · simp only [Finset.mem_singleton, Fin.reduceEq, not_false_eq_true, Finset.sum_insert,
      Finset.sum_singleton, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    norm_num

/-- The mean of `θ₀ + θ₁` under the flat law on the triangle is `2 / 3`, read off from the
beta law `Beta(2, 1)`; each coordinate has mean `1 / 3`. -/
example : ∫ θ, ∑ j ∈ ({0, 1} : Finset (Fin 3)), θ j ∂dirichletMeasure (fun _ : Fin 3 ↦ (1 : ℝ)) =
    2 / 3 := by
  have hS : Measurable fun θ : Fin 3 → ℝ ↦ ∑ j ∈ ({0, 1} : Finset (Fin 3)), θ j :=
    Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
  calc ∫ θ, ∑ j ∈ ({0, 1} : Finset (Fin 3)), θ j ∂dirichletMeasure (fun _ : Fin 3 ↦ (1 : ℝ))
      = ∫ x, x ∂(dirichletMeasure fun _ : Fin 3 ↦ (1 : ℝ)).map
          (fun θ ↦ ∑ j ∈ ({0, 1} : Finset (Fin 3)), θ j) :=
        (integral_map hS.aemeasurable aestronglyMeasurable_id).symm
    _ = ∫ x, x ∂betaMeasure 2 1 := by
        rw [map_sum_dirichletMeasure_one (by decide) (by decide),
          show ({0, 1} : Finset (Fin 3)).card = 2 from rfl]
        norm_num
    _ = 2 / 3 := by
        rw [integral_id_betaMeasure (by norm_num) (by norm_num)]
        norm_num

/-- The second moment of `θ₀ + θ₁` under the flat law on the triangle is
`2⁽²⁾ / 3⁽²⁾ = (2 · 3) / (3 · 4) = 1 / 2`. -/
example : ∫ θ, (∑ j ∈ ({0, 1} : Finset (Fin 3)), θ j) ^ 2
    ∂dirichletMeasure (fun _ : Fin 3 ↦ (1 : ℝ)) = 1 / 2 := by
  rw [integral_sum_pow_dirichletMeasure (fun _ ↦ one_pos),
    show ({0, 1} : Finset (Fin 3)) = {0, 1} from rfl]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    show ({0, 1} : Finset (Fin 3)).card = 2 from rfl, ascPochhammer_succ_eval,
    ascPochhammer_zero, eval_one]
  norm_num

/-- The empty block has moments `0⁽ᵐ⁾ / A⁽ᵐ⁾ = 0` for `m ≥ 1`. -/
example : ∫ θ, (∑ j ∈ (∅ : Finset (Fin 3)), θ j) ^ 3 ∂dirichletMeasure ![2, 3, 4] = 0 := by
  rw [integral_sum_pow_dirichletMeasure (fun i ↦ by fin_cases i <;> norm_num)]
  simp [ascPochhammer_succ_eval]

/-- Weighting `Dir(1, 1)` by `θ₀` gives `1 / 2` times `Dir(2, 1)`. -/
example : (dirichletMeasure fun _ : Fin 2 ↦ (1 : ℝ)).withDensity
      (fun θ ↦ ENNReal.ofReal (θ 0)) =
    ENNReal.ofReal (1 / 2) • dirichletMeasure ((fun _ : Fin 2 ↦ (1 : ℝ)) + Pi.single 0 1) := by
  rw [withDensity_ofReal_dirichletMeasure (fun _ ↦ one_pos)]
  norm_num

/-- The empty block sums to `0` almost surely. -/
example : ∀ᵐ θ ∂dirichletMeasure ![2, 3, 4], ∑ j ∈ (∅ : Finset (Fin 3)), θ j = 0 :=
  ae_sum_dirichletMeasure_eq_zero _ rfl

/-- The full block sums to `1` almost surely. -/
example : ∀ᵐ θ ∂dirichletMeasure ![2, 3, 4], ∑ j, θ j = 1 :=
  ae_sum_dirichletMeasure_eq_one _ (by simp)

/-- The law of the empty block sum is the point mass at `0`. -/
example : (dirichletMeasure fun _ : Fin 3 ↦ (1 : ℝ)).map
    (fun θ ↦ ∑ j ∈ (∅ : Finset (Fin 3)), θ j) = Measure.dirac 0 :=
  map_sum_dirichletMeasure_eq_dirac_zero (fun _ ↦ one_pos) rfl

/-- The law of the full block sum is the point mass at `1`, not a beta law. -/
example : (dirichletMeasure ![2, 3, 4]).map (fun θ ↦ ∑ j, θ j) = Measure.dirac 1 :=
  map_sum_dirichletMeasure_eq_dirac_one (fun i ↦ by fin_cases i <;> norm_num) (by simp)

end MathlibExtTest.Probability.Distributions.DirichletSubset
