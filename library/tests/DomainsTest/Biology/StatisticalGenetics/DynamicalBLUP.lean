/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.DynamicalBLUP

/-! # Tests for the dynamical BLUP update

Two parents with relative fitnesses $1/2$ and $3/2$ and predicted deviations $0$ and $2$, whose
descendants keep their parents' predictions: the mean prediction rises by
$\operatorname{cov}(w, \hat z') = 1/2$. For one trait without plasticity, with $G = E = 1$ and
phenotypes $0$ and $2$, the breeder's equation gives the change $\frac12 \cdot \frac12 = 1/4$.
For one trait with an intercept and a slope, $Z = (1\ \ u)$ and $G = E = I_2$, the population
identity has the matrix $(1 + u^2)^{-1}(1, u)^\top$.
-/

@[expose] public section

namespace DomainsTest.Biology.StatisticalGenetics.DynamicalBLUP

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped Kronecker BigOperators
open MathlibExt.Biology.StatisticalGenetics.MixedModel
open Domains.Biology.StatisticalGenetics.DynamicalBLUP

/-- The relative fitnesses $1/2$ and $3/2$ have mean $1$. -/
theorem mean_fitness : 𝔼 i, (![1 / 2, 3 / 2] : Fin 2 → ℝ) i = 1 := by
  simp [Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]
  norm_num

/-- Robertson's theorem on two parents: the mean prediction rises by $1/2$. -/
example : (∑ i, (![1 / 2, 3 / 2] : Fin 2 → ℝ) i * (![0, 2] : Fin 2 → ℝ) i) /
      ∑ i, (![1 / 2, 3 / 2] : Fin 2 → ℝ) i - 𝔼 i, (![0, 2] : Fin 2 → ℝ) i = 1 / 2 := by
  rw [offspring_mean_sub_eq_cov mean_fitness (by simp)]
  simp [Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]
  norm_num

/-- The inverse of $1 + 1$ as a $1 \times 1$ matrix. -/
theorem inv_one_add_one : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1)⁻¹ = (1 / 2 : ℝ) • 1 := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i; fin_cases j
  simp
  norm_num

/-- One trait without plasticity, $G = E = 1$, phenotypes $0$ and $2$, fitnesses $1/2$ and
$3/2$: the breeder's equation gives the change $1/4$ of the mean predicted intercept. -/
example (b : Fin 1 → ℝ) (x : Fin 2 → Fin 1 → ℝ)
    (hmme : IsMMESolution
      (Matrix.of fun (ji : Fin 1 × Fin 2) (j : Fin 1) => if ji.1 = j then (1 : ℝ) else 0)
      (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ) ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℝ)) ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun ji => (![0, 2] : Fin 2 → ℝ) ji.2) b (fun ki => x ki.2 ki.1))
    (d : Fin 2 → Fin 1 → ℝ)
    (h7 : ∀ j, 𝔼 i, (![1 / 2, 3 / 2] : Fin 2 → ℝ) i * (d i j - x i j) = 0) :
    (∑ i, (![1 / 2, 3 / 2] : Fin 2 → ℝ) i * d i 0) / ∑ i, (![1 / 2, 3 / 2] : Fin 2 → ℝ) i -
      𝔼 i, x i 0 = 1 / 4 := by
  rw [update_eq_breeder mean_fitness PosDef.one PosDef.one (fun i _ => (![0, 2] : Fin 2 → ℝ) i)
    b x hmme d h7 0, inv_one_add_one]
  simp [mulVec, dotProduct, Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]
  norm_num

/-- One trait with an intercept and a slope on a cue $u$, so $Z = (1\ \ u)$, and
$G = E = I_2$: the population identity reads
$\operatorname{cov}(w, \theta) = (1 + u^2)^{-1} (1, u)^\top \operatorname{cov}(w, y)$. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (u : ℝ)
    {a e : Ω → EuclideanSpace ℝ (Fin 2)} (ha : Measurable a) (he : Measurable e)
    (hind : IndepFun a e P) (hal : P.map a = multivariateGaussian 0 1)
    (hel : P.map e = multivariateGaussian 0 1) (θbar : EuclideanSpace ℝ (Fin 2))
    {W : EuclideanSpace ℝ (Fin 1) → ℝ} (hW : Measurable W)
    (hW2 : MemLp (fun ω => W (toEuclideanLin !![1, u] (θbar + a ω + e ω))) 2 P) :
    (∫ ω, (W (toEuclideanLin !![1, u] (θbar + a ω + e ω)) -
        ∫ ω', W (toEuclideanLin !![1, u] (θbar + a ω' + e ω')) ∂P) •
        (θbar + a ω + e ω - θbar) ∂P) =
      toEuclideanLin !![1 / (1 + u ^ 2); u / (1 + u ^ 2)]
        (∫ ω, (W (toEuclideanLin !![1, u] (θbar + a ω + e ω)) -
          ∫ ω', W (toEuclideanLin !![1, u] (θbar + a ω' + e ω')) ∂P) •
          (toEuclideanLin !![1, u] (θbar + a ω + e ω) - toEuclideanLin !![1, u] θbar) ∂P) := by
  have hZ : Function.Injective (!![1, u] : Matrix (Fin 1) (Fin 2) ℝ).vecMul := by
    intro v v' h
    have h0 := congrFun h 0
    simp [vecMul, dotProduct] at h0
    ext i
    fin_cases i
    simpa using h0
  have h := (cov_params_eq_of_selection_on_traits (Z := !![1, u]) PosDef.one PosDef.one hZ ha he
    hind hal hel θbar (fun _ => rfl) (fun _ => rfl) hW hW2).1
  have hpos : 0 < 1 + u ^ 2 := by positivity
  have hT : (!![1, u] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ = !![1; u] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h2 : (1 : Matrix (Fin 2) (Fin 2) ℝ) + 1 = (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  have hV : ((!![1, u] : Matrix (Fin 1) (Fin 2) ℝ) * (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) *
      (!![1; u] : Matrix (Fin 2) (Fin 1) ℝ))⁻¹ =
      !![1 / (2 * (1 + u ^ 2))] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
    field_simp
  have hK : (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) * (!![1; u] : Matrix (Fin 2) (Fin 1) ℝ) *
      (!![1 / (2 * (1 + u ^ 2))] : Matrix (Fin 1) (Fin 1) ℝ) =
      !![1 / (1 + u ^ 2); u / (1 + u ^ 2)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> field_simp
  rw [h2, hT, hV, hK] at h
  exact h

end DomainsTest.Biology.StatisticalGenetics.DynamicalBLUP
