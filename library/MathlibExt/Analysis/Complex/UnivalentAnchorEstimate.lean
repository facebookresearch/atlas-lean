/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.DiskSeparation
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The squared Vandermonde and the disk kernel

For a tuple of points in neighborhoods of anchor points, use both copies of every
Vandermonde difference to pay for the logarithmic pair interactions of the anchors.
-/

public section

open Finset Metric MeasureTheory Real
open scoped ComplexConjugate

namespace Complex

variable {k : ℕ} {u z : Fin k → ℂ}

private lemma norm_vandermonde_mul_le (hu : ∀ i, ‖u i‖ < 1)
    (hz : ∀ i, ‖z i - u i‖ ≤ 10 * (1 - ‖u i‖)) :
    ‖(Matrix.vandermonde fun i => conj (z i)).det‖ *
      rexp (∑ i, ∑ j ∈ Ioi i, (Real.log 2 - Real.log ‖1 - conj (u j) * u i‖)) ≤
      (42 ^ k : ℝ) ^ k := by
  have hdist (i j : Fin k) : ‖z j - z i‖ ≤ 21 * ‖1 - conj (u j) * u i‖ := by
    have hi := (depth_le_diskDenom (hu j) (u i)).trans_eq (diskDenom_symm _ _)
    have hj := depth_le_diskDenom (hu i) (u j)
    rw [norm_sub_rev]
    linarith [norm_sub_le_diskDenom (hu i) (hu j), hz i, hz j,
      norm_sub_le_norm_sub_add_norm_sub (z i) (u i) (z j),
      norm_sub_le_norm_sub_add_norm_sub (u i) (u j) (z j), norm_sub_rev (u j) (z j)]
  rw [Matrix.det_vandermonde, norm_prod, Real.exp_sum, ← prod_mul_distrib]
  have hcard : (42 ^ k : ℝ) ^ k = ∏ _ : Fin k, (42 ^ k : ℝ) := by simp
  rw [hcard]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  rw [norm_prod, Real.exp_sum, ← prod_mul_distrib]
  refine le_trans (b := ∏ _j ∈ Ioi i, (42 : ℝ)) ?_ ?_
  · refine prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
    have hd := (sub_pos.mpr (hu j)).trans_le (depth_le_diskDenom (hu i) _)
    rw [← map_sub, norm_conj, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      Real.exp_log hd, ← mul_div_assoc, div_le_iff₀ hd]
    linarith [hdist i j]
  · rw [prod_const]
    exact pow_le_pow_right₀ (by norm_num) ((card_le_univ _).trans_eq (Fintype.card_fin k))

/-- Let `G` be analytic on a neighborhood of the closed unit disk with `G(0) = 0`.
For `k > 0` suppose the `k` anchors and points satisfy `‖uᵢ‖ < 1` and
`‖zᵢ - uᵢ‖ ≤ 10 (1 - ‖uᵢ‖)` for every `i`. Let `0 < p ≤ 1/2` and `‖w‖ ≤ R < 1`.
Assume the integral of `‖G'‖²` on the closed unit disk divided by `π` is at most
`2 Re G(w) + C`. The squared modulus of the Vandermonde determinant of the conjugates
of the `zᵢ`, times the product of `exp(Re G(uᵢ)) (1 - ‖uᵢ‖)^p`, is at most
`42^(2k²) exp(−log(1 - R) + (C - log(1 - R)) / (4p))`. -/
theorem norm_vandermonde_sq_mul_le {G : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G (closedBall 0 1))
    (h0 : G 0 = 0) (hk : 0 < k) (hu : ∀ i, ‖u i‖ < 1)
    (hz : ∀ i, ‖z i - u i‖ ≤ 10 * (1 - ‖u i‖))
    {p R C : ℝ} {w : ℂ} (hp : 0 < p) (hp' : p ≤ 1 / 2) (hw : ‖w‖ ≤ R) (hR : R < 1)
    (hE : (∫ t in closedBall (0 : ℂ) 1, ‖deriv G t‖ ^ 2) / π ≤ 2 * (G w).re + C) :
    ‖(Matrix.vandermonde fun i => conj (z i)).det‖ ^ 2 *
      (∏ i, (rexp (G (u i)).re * (1 - ‖u i‖) ^ p)) ≤
        ((42 ^ k : ℝ) ^ k) ^ 2 * rexp (-Real.log (1 - R) + (C - Real.log (1 - R)) / (4 * p)) := by
  have h := sum_re_sub_pair_charge_le hG h0 hk u hu hp hp' hw hR hE
  have he (i : Fin k) : rexp (G (u i)).re * (1 - ‖u i‖) ^ p =
      rexp ((G (u i)).re + p * Real.log (1 - ‖u i‖)) := by
    rw [Real.exp_add, Real.rpow_def_of_pos (sub_pos.mpr (hu i)), mul_comm p]
  simp_rw [he, ← Real.exp_sum]
  have hsq := pow_le_pow_left₀ (by positivity) (norm_vandermonde_mul_le hu hz) 2
  refine le_trans ?_ (mul_le_mul hsq (Real.exp_le_exp.mpr h) (Real.exp_pos _).le (by positivity))
  rw [mul_pow, Real.exp_sub, two_mul, Real.exp_add, ← sq]
  field_simp
  exact le_rfl

end Complex
