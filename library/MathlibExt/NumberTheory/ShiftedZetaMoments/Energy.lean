/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.Majorization
import MathlibExt.NumberTheory.DirichletPolynomial.MeanSquare

/-!
# Comparison of mean squares with fourth-root averages

Nonnegative correlations allow repeated indices to be grouped without losing the diagonal
contribution. For a positive interval parameter `T` and logarithmic index bound at most
`(log T)/2`, the integral from `T` to `2T` of the squared norm of a majorized Dirichlet
polynomial is at most `5T` times the mean square of the majorant on the fourth roots.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Finset Complex MetaMathlibExt.DirichletPolynomial
open scoped ComplexConjugate BigOperators

variable {P : Finset ℕ} {D E : ℝ} {F F' : ℝ → ℂ} {G G' : (P → Fin 4) → ℂ}

private lemma real_pair_sum {ι κ : Type} (s : Finset ι) (u : Finset κ) (a : ι → ℝ)
    (b : κ → ℝ) (x : ι → ℂ) (y : κ → ℂ) :
    ((∑ i ∈ s, (a i : ℂ) * x i) * conj (∑ j ∈ u, (b j : ℂ) * y j)).re =
      ∑ i ∈ s, ∑ j ∈ u, a i * b j * (x i * conj (y j)).re := by
  rw [map_sum, sum_mul_sum, re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, conj_ofReal, mul_mul_mul_comm]
  simp [mul_re, mul_im]

/-- Majorants of any two finite Dirichlet polynomials on the same coordinate set
have nonnegative average real inner product, with no length restriction. -/
theorem Majorizes.correlation (h : Majorizes D F G) (h' : Majorizes E F' G') :
    0 ≤ 𝔼 w, (G w * conj (G' w)).re := by
  obtain ⟨ι, f, n, c, d, a, _, e⟩ := h
  obtain ⟨κ, g, m, u, v, a', _, e'⟩ := h'
  simp_rw [e, e', real_pair_sum univ univ d v (fun i => rootPhase (n i) _)
    (fun j => rootPhase (m j) _), expect_sum_comm]
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  rw [← mul_expect]
  exact mul_nonneg (mul_nonneg ((norm_nonneg _).trans (a i).2.2)
    ((norm_nonneg _).trans (a' j).2.2)) (rootPhase_nonneg _ _ _)

private lemma diagonal_le (P S : Finset ℕ) (d : ℕ → ℝ) (hd : ∀ i ∈ S, 0 ≤ d i) :
    ∑ i ∈ S, d i ^ 2 ≤ 𝔼 w : P → Fin 4, ‖∑ i ∈ S, (d i : ℂ) * rootPhase i w‖ ^ 2 := by
  have he (w : P → Fin 4) := real_pair_sum S S d d (fun i => rootPhase i w)
    (fun i => rootPhase i w)
  simp only [mul_conj, ofReal_re, normSq_eq_norm_sq] at he
  simp_rw [he, expect_sum_comm]
  refine sum_le_sum fun i hi => ?_
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun j =>
    𝔼 w : P → Fin 4, d i * d j * (rootPhase i w * conj (rootPhase j w)).re) ?_ hi)
  · simp [mul_conj, normSq_eq_norm_sq, sq]
  · intro j hj
    rw [← mul_expect]
    exact mul_nonneg (mul_nonneg (hd i hi) (hd j hj)) (rootPhase_nonneg _ _ _)

/-- If `T > 0` and `2D ≤ log T`, coefficient majorization with logarithmic bound `D`
bounds the integral of the squared norm on `[T, 2T]` by `5T` times the average squared norm
of the majorant. This uses `MetaMathlibExt.DirichletPolynomial.integral_norm_sq_le`. -/
theorem Majorizes.integral_le (h : Majorizes D F G) {T : ℝ} (hT : 0 < T)
    (hD : 2 * D ≤ Real.log T) :
    (∫ t in T..2 * T, ‖F t‖ ^ 2) ≤ 5 * T * 𝔼 w, ‖G w‖ ^ 2 := by
  obtain ⟨ι, f, n, c, d, a, b, e⟩ := h
  let N := ⌊Real.exp D⌋₊
  let S := Icc 1 N
  let s (j : ℕ) := univ.filter (fun i => n i = j)
  have hn (i) (_ : i ∈ univ) : n i ∈ S :=
    mem_Icc.mpr ⟨(a i).1, Nat.le_floor ((Real.log_le_iff_le_exp (by
      exact_mod_cast (a i).1)).mp (a i).2.1)⟩
  have hf {K : Type} [CommSemiring K] (u : ι → K) (v : ℕ → K) :
      ∑ i, u i * v (n i) = ∑ j ∈ S, (∑ i ∈ s j, u i) * v j := by
    rw [← sum_fiberwise_of_maps_to hn]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  have hF : F = value N (fun j => ∑ i ∈ s j, c i) := by
    funext t
    rw [b, hf c (fun n => wave n t)]
    unfold value wave
    exact sum_congr rfl fun j _ => by rw [mul_comm (t : ℂ) I, ← mul_assoc]
  have hG (w) : G w = ∑ j ∈ S, ((∑ i ∈ s j, d i : ℝ) : ℂ) * rootPhase j w := by
    rw [e, hf (fun i => (d i : ℂ)) (fun j => rootPhase j w)]
    simp [ofReal_sum]
  rw [hF]
  simp_rw [hG]
  refine (integral_norm_sq_le N _ (by linarith : T ≤ 2 * T)).trans
    (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · have hN : (N : ℝ) ^ 2 ≤ T := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.exp_pos D).le) 2).trans ?_
      rw [← Real.exp_nat_mul]
      norm_num
      exact (Real.exp_le_exp.mpr hD).trans_eq (Real.exp_log hT)
    by_cases h0 : N = 0
    · simp [h0]; linarith
    have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < N by positivity)
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg N)]
  · have hd (i) : 0 ≤ d i := (norm_nonneg _).trans (a i).2.2
    refine le_trans ?_ (diagonal_le P S (fun j => ∑ i ∈ s j, d i)
      fun _ _ => sum_nonneg fun i _ => hd i)
    exact sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sum_le _ _).trans (sum_le_sum fun i _ => (a i).2.2)) 2

end MathlibExt.NumberTheory.ShiftedZetaMoments
