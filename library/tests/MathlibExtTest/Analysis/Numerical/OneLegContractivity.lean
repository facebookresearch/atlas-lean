/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.OneLegContractivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Tests for contractivity of one-leg methods

The first example obtains a common matrix from the existing G-stability specification.
The other examples verify the step relation for all shifts and the stability inequality
for arbitrary data. They use an affine field with a negatively scaled method and a
two-step method with different weights on the two time levels.
-/

open MathlibExt.Analysis.Numerical
open LinearMultistepData

-- The witness returned by G-stability works for every step of these solutions.
example {k m : ℕ} {hk : 0 < k} {α β : Fin (k + 1) → ℝ}
    {hα : α (Fin.last k) ≠ 0} {h₀ : α 0 ≠ 0 ∨ β 0 ≠ 0}
    {hs : (linearMultistepMethod k hk α β hα h₀).sigma.eval 1 ≠ 0}
    (stable : (gStable k hk m α β hα h₀ hs).val)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hf : IsDissipativeSystem 0 (fun _ => f)) {h : ℝ} (hh : 0 < h)
    {u v : ℕ → EuclideanSpace ℝ (Fin m)}
    (hu : ∀ j, (linearMultistepMethod k hk α β hα h₀).IsOneLegStep f h u j)
    (hv : ∀ j, (linearMultistepMethod k hk α β hα h₀).IsOneLegStep f h v j) :
    ∃ G : Matrix (Fin k) (Fin k) ℝ, G.PosDef ∧ ∀ n,
      gNorm k m G (fun i => (u - v) (n + 1 + (k - 1 - i.val))) ≤
        gNorm k m G (fun i => (u - v) (n + (k - 1 - i.val))) := by
  obtain ⟨G, hG⟩ := (gStable k hk m α β hα h₀ hs).property.mp stable
  exact ⟨G, hG.1, fun n => oneLeg_gNorm_sub_le (hk := hk) (α := α) (β := β)
    (hα := hα) (h₀ := h₀) hG hf hh hu hv n⟩

-- Implicit Euler with s = -2 and h = 1/2, for the field x ↦ w - x.
example (w : EuclideanSpace ℝ (Fin 1)) (n : ℕ) :
    let y (c : ℝ) (j : ℕ) := w + (c * (2 / 3 : ℝ) ^ j) • w
    gNorm 1 1 1 (fun _ => y 1 (n + 1) - y (3 / 2) (n + 1)) ≤
      gNorm 1 1 1 (fun _ => y 1 n - y (3 / 2) n) := by
  intro y
  let α : Fin 2 → ℝ := ![2, -2]
  let β : Fin 2 → ℝ := ![0, -2]
  have hα : α (Fin.last 1) ≠ 0 := by norm_num [α]
  have h₀ : α 0 ≠ 0 ∨ β 0 ≠ 0 := Or.inl (by norm_num [α])
  let f := fun x : EuclideanSpace ℝ (Fin 1) => w - x
  have hf : IsDissipativeSystem 0 (fun _ => f) := by
    intro _ _ x z
    change inner ℝ (w - x - (w - z)) (x - z) ≤ 0
    rw [show w - x - (w - z) = -(x - z) by module, inner_neg_left]
    exact neg_nonpos.mpr real_inner_self_nonneg
  have step (c : ℝ) (j : ℕ) :
      (linearMultistepMethod 1 one_pos α β hα h₀).IsOneLegStep f (1 / 2) (y c) j := by
    rw [isOneLegStep_iff_coefficients, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [α, β, f, y, pow_succ]
    module
  suffices cmp :
      gNorm 1 1 1 (fun i => (y 1 - y (3 / 2)) (n + 1 + (1 - 1 - i.val))) ≤
        gNorm 1 1 1 (fun i => (y 1 - y (3 / 2)) (n + (1 - 1 - i.val))) by
    simpa using cmp
  refine oneLeg_gNorm_sub_le (hk := one_pos) (α := α) (β := β) (hα := hα) (h₀ := h₀)
    (G := 1) ⟨Matrix.PosDef.one, ?_⟩ hf (by norm_num : (0 : ℝ) < 1 / 2)
    (step 1) (step (3 / 2)) n
  intro z j
  have energy (Z : Fin 1 → EuclideanSpace ℝ (Fin 1)) :
      gNorm 1 1 1 Z ^ 2 = ‖Z 0‖ ^ 2 := by
    rw [gNorm, Fin.sum_univ_one, Fin.sum_univ_one, Matrix.one_apply_eq, one_mul,
      real_inner_self_eq_norm_sq, Real.sq_sqrt (sq_nonneg _)]
  have op (c : Fin 2 → ℝ) :
      ((Polynomial.ofFn 2 c).sum fun i a => a • z (j + i)) =
        c 0 • z j + c 1 • z (j + 1) := by
    rw [Polynomial.sum_over_range' (f := fun i a => a • z (j + i)) _
      (fun _ => zero_smul ℝ _) 2 (Polynomial.ofFn_natDegree_lt (by norm_num) c)]
    simp [Finset.sum_range_succ]
  rw [energy, energy, sigma_eval_one, Fin.sum_univ_two]
  simp only [linearMultistepMethod, op]
  change ‖z (j + 1)‖ ^ 2 - ‖z j‖ ^ 2 ≤
    2 * inner ℝ ((2 : ℝ) • z j + (-2 : ℝ) • z (j + 1))
      ((0 : ℝ) • z j + (-2 : ℝ) • z (j + 1)) / (0 + -2 : ℝ) ^ 2
  simp only [zero_smul, zero_add, inner_add_left, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq]
  have hd := sq_nonneg ‖z j - z (j + 1)‖
  rw [norm_sub_sq_real] at hd
  norm_num
  linarith only [hd]

-- The first three states are 0, w, w/2. For a unit vector the squared norms are
-- 2 and 3/2. Reversing both blocks would give 1 and 9/4.
example (w : EuclideanSpace ℝ (Fin 1)) :
    let y (j : ℕ) := ((2 / 3 : ℝ) * (1 - (-1 / 2 : ℝ) ^ j)) • w
    let G := Matrix.diagonal ![(2 : ℝ), 1]
    gNorm 2 1 G ![y 2, y 1] ≤ gNorm 2 1 G ![y 1, y 0] := by
  intro y G
  let α : Fin 3 → ℝ := ![-1, -1, 2]
  let β : Fin 3 → ℝ := ![0, 0, 1]
  have hk : 0 < (2 : ℕ) := by decide
  have hα : α (Fin.last 2) ≠ 0 := by norm_num [α]
  have h₀ : α 0 ≠ 0 ∨ β 0 ≠ 0 := Or.inl (by norm_num [α])
  have hG : G.PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i <;> norm_num
  let f := fun _ : EuclideanSpace ℝ (Fin 1) => (0 : EuclideanSpace ℝ (Fin 1))
  have hf : IsDissipativeSystem 0 (fun _ => f) := by
    intro _ _ x z
    simp [f]
  have hβ : (∑ i, β i) ≠ 0 := by
    rw [Fin.sum_univ_three]
    norm_num [β]
  have step (j : ℕ) :
      (linearMultistepMethod 2 hk α β hα h₀).IsOneLegStep f 1 y j := by
    rw [isOneLegStep_iff_coefficients]
    refine ⟨hβ, ?_⟩
    rw [Fin.sum_univ_three]
    change (-1 : ℝ) • y j + (-1 : ℝ) • y (j + 1) + (2 : ℝ) • y (j + 1 + 1) =
      (1 * ∑ i, β i : ℝ) • (0 : EuclideanSpace ℝ (Fin 1))
    rw [smul_zero]
    dsimp [y]
    rw [pow_succ _ (j + 1), pow_succ _ j]
    module
  have rest (j : ℕ) :
      (linearMultistepMethod 2 hk α β hα h₀).IsOneLegStep f 1 0 j := by
    rw [isOneLegStep_iff_coefficients]
    exact ⟨hβ, by simp [f]⟩
  have pair (j : ℕ) :
      ![y (j + 1), y j] = fun i : Fin 2 => (y - 0) (j + (2 - 1 - i.val)) := by
    funext i
    fin_cases i <;> simp
  rw [pair 1, pair 0]
  refine oneLeg_gNorm_sub_le (hk := hk) (α := α) (β := β) (hα := hα) (h₀ := h₀)
    (G := G) ⟨hG, ?_⟩ hf one_pos step rest 0
  intro z j
  have energy (Z : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
      gNorm 2 1 G Z ^ 2 = 2 * ‖Z 0‖ ^ 2 + ‖Z 1‖ ^ 2 := by
    have hp : 0 ≤ 2 * ‖Z 0‖ ^ 2 + ‖Z 1‖ ^ 2 :=
      add_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (sq_nonneg _)
    norm_num [gNorm, G, Matrix.diagonal_apply, Fin.sum_univ_two, real_inner_self_eq_norm_sq,
      Real.sq_sqrt hp]
  have op (c : Fin 3 → ℝ) :
      ((Polynomial.ofFn 3 c).sum fun i a => a • z (j + i)) =
        c 0 • z j + c 1 • z (j + 1) + c 2 • z (j + 2) := by
    rw [Polynomial.sum_over_range' (f := fun i a => a • z (j + i)) _
      (fun _ => zero_smul ℝ _) 3 (Polynomial.ofFn_natDegree_lt (by norm_num) c)]
    simp [Finset.sum_range_succ]
  rw [energy, energy, sigma_eval_one, Fin.sum_univ_three]
  simp only [linearMultistepMethod, op]
  change 2 * ‖z (j + 2)‖ ^ 2 + ‖z (j + 1)‖ ^ 2 -
      (2 * ‖z (j + 1)‖ ^ 2 + ‖z j‖ ^ 2) ≤
    2 * inner ℝ ((-1 : ℝ) • z j + (-1 : ℝ) • z (j + 1) + (2 : ℝ) • z (j + 2))
      ((0 : ℝ) • z j + (0 : ℝ) • z (j + 1) + (1 : ℝ) • z (j + 2)) / (0 + 0 + 1 : ℝ) ^ 2
  simp only [zero_smul, zero_add, one_smul, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, one_pow, div_one]
  have ha := sq_nonneg ‖z j - z (j + 2)‖
  have hb := sq_nonneg ‖z (j + 1) - z (j + 2)‖
  rw [norm_sub_sq_real] at ha hb
  linarith only [ha, hb]
