/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.GStability
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for G-stability

* The trapezium rule (`k = 1`, `α = (-1, 1)`, `β = (1/2, 1/2)`), whose one-leg twin is the
  implicit midpoint rule, is G-stable in every dimension `m`, with the `1 × 1` identity matrix as
  `G`: both sides of the defining inequality equal `‖zₙ₊₁‖² - ‖zₙ‖²`.
* Explicit Euler (`k = 1`, `α = (-1, 1)`, `β = (1, 0)`) is not G-stable in dimension `1`: for
  `z₀ = 0` and a unit vector `z₁`, the left side of the inequality at `n = 0` is the entry of `G`,
  which is positive, while the right side is `0`.
-/

open MathlibExt.Analysis.Numerical
open LinearMultistepData

-- The characteristic sums of a one-step method, as two terms.
private theorem rho_sum_one (α β : Fin 2 → ℝ) (hα : α (Fin.last 1) ≠ 0)
    (h₀ : α 0 ≠ 0 ∨ β 0 ≠ 0) {E : Type*} [AddCommGroup E] [Module ℝ E] (z : ℕ → E) (n : ℕ) :
    ((linearMultistepMethod 1 one_pos α β hα h₀).rho.sum fun j a => a • z (n + j)) =
      α 0 • z n + α 1 • z (n + 1) := by
  change ((Polynomial.ofFn 2 α).sum fun j a => a • z (n + j)) = _
  rw [Polynomial.sum_over_range' (f := fun j a => a • z (n + j)) _ (fun _ => zero_smul ℝ _) 2
    (Polynomial.ofFn_natDegree_lt (by norm_num) α)]
  simp [Finset.sum_range_succ, Polynomial.ofFn_coeff_eq_val_of_lt]

private theorem sigma_sum_one (α β : Fin 2 → ℝ) (hα : α (Fin.last 1) ≠ 0)
    (h₀ : α 0 ≠ 0 ∨ β 0 ≠ 0) {E : Type*} [AddCommGroup E] [Module ℝ E] (z : ℕ → E) (n : ℕ) :
    ((linearMultistepMethod 1 one_pos α β hα h₀).sigma.sum fun j b => b • z (n + j)) =
      β 0 • z n + β 1 • z (n + 1) := by
  change ((Polynomial.ofFn 2 β).sum fun j b => b • z (n + j)) = _
  rw [Polynomial.sum_over_range' (f := fun j b => b • z (n + j)) _ (fun _ => zero_smul ℝ _) 2
    (Polynomial.ofFn_natDegree_lt (by norm_num) β)]
  simp [Finset.sum_range_succ, Polynomial.ofFn_coeff_eq_val_of_lt]

-- The squared G-norm of a block of one vector.
private theorem gNorm_one_sq (m : ℕ) (G : Matrix (Fin 1) (Fin 1) ℝ) (hG : 0 ≤ G 0 0)
    (Z : Fin 1 → EuclideanSpace ℝ (Fin m)) : gNorm 1 m G Z ^ 2 = G 0 0 * ‖Z 0‖ ^ 2 := by
  rw [gNorm, Fin.sum_univ_one, Fin.sum_univ_one, real_inner_self_eq_norm_sq,
    Real.sq_sqrt (mul_nonneg hG (sq_nonneg _))]

-- The trapezium rule is G-stable in every dimension, with `G = 1`.
example (m : ℕ) :
    (gStable 1 one_pos m ![-1, 1] ![1 / 2, 1 / 2] (by norm_num) (Or.inl (by norm_num))
      (by rw [sigma_eval_one, Fin.sum_univ_succ, Fin.sum_univ_one]; norm_num)).val := by
  refine (gStable 1 one_pos m _ _ _ _ _).property.2 ⟨1, Matrix.PosDef.one, fun z n => le_of_eq ?_⟩
  rw [gNorm_one_sq _ _ (by simp), gNorm_one_sq _ _ (by simp), rho_sum_one, sigma_sum_one,
    sigma_eval_one, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [Matrix.one_apply_eq, one_mul, Fin.val_zero, Nat.sub_self, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (z n) (z (n + 1))]
  ring

-- Explicit Euler is not G-stable in dimension `1`.
example : ¬ (gStable 1 one_pos 1 ![-1, 1] ![1, 0] (by norm_num) (Or.inl (by norm_num))
    (by rw [sigma_eval_one, Fin.sum_univ_succ, Fin.sum_univ_one]; norm_num)).val := by
  rw [(gStable 1 one_pos 1 _ _ _ _ _).property]
  rintro ⟨G, hG, h⟩
  have hg : 0 < G 0 0 := hG.diag_pos
  let z : ℕ → EuclideanSpace ℝ (Fin 1) := fun i => if i = 1 then EuclideanSpace.single 0 1 else 0
  have h1 := h z 0
  rw [gNorm_one_sq _ _ hg.le, gNorm_one_sq _ _ hg.le, rho_sum_one, sigma_sum_one,
    sigma_eval_one, Fin.sum_univ_succ, Fin.sum_univ_one] at h1
  simp [z] at h1
  linarith
