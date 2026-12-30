/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SemigroupPrimes.PrimeWeights
import Mathlib.Tactic.FieldSimp

/-!
# A finite estimate for the prime sum

For a primitive additive character modulo positive `q`, take `T > 0` with
`q ≤ exp (3 * log T / 4)` and choose `z = log T / scale K ≥ 32`. The estimate for
the normalized sum uses the same factor `(1/4)^K` for the relative mesh and the
decay in the sieve bound.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SemigroupPrimes

open Real Chebyshev

/-- The factor `64 * (K + 1)` relating the logarithms of the prime and sieve cutoffs. -/
def scale (K : ℕ) : ℝ := 64 * (K + 1 : ℝ)

private theorem scale_ge (K : ℕ) : 64 ≤ scale K := by
  unfold scale
  linarith [Nat.cast_nonneg (α := ℝ) K]

/-- The scale is positive at every natural truncation parameter `K`. -/
theorem scale_pos (K : ℕ) : 0 < scale K := by linarith [scale_ge K]

/-- The relative width `(1/4)^K` for the geometric partition. -/
def mesh (K : ℕ) : ℝ := (1 / 4) ^ K

private theorem mesh_pos (K : ℕ) : 0 < mesh K := by unfold mesh; positivity

private theorem mesh_le (K : ℕ) : mesh K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

variable {z T : ℝ} {K q : ℕ}

private theorem exp_small (hT : 0 < T) {a : ℝ} (ha : a + z ≤ log T) :
    exp a ≤ T * exp (-z) := by
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), ← exp_add]
  exact (le_log_iff_exp_le hT).mp ha

private theorem rounding_bound (hT : 0 < T) (hz : 32 ≤ z) (he : log T = scale K * z)
    (hq : (q : ℝ) ≤ exp (3 * log T / 4)) :
    exp (4 * (K + 1 : ℝ) * z) * (depth z + (q : ℝ)) ≤ 2 * (T * exp (-z)) := by
  have hl : 64 * z ≤ log T := he.symm ▸
    mul_le_mul_of_nonneg_right (scale_ge K) (by linarith)
  have hd : (depth z : ℝ) ≤ exp (3 * log T / 4) := by
    have h : (depth z : ℝ) < 2 * z + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith [add_one_le_exp (3 * log T / 4)]
  refine (mul_le_mul_of_nonneg_left (add_le_add hd hq)
    (exp_pos (4 * (K + 1 : ℝ) * z)).le).trans ?_
  rw [← two_mul, mul_left_comm, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_small hT
  unfold scale at he
  linarith

/-- The sum of the normalized error terms for the prime powers and small primes, change of
logarithmic weight, sifted sum, rectangles, and excess pairs at parameter `K`, cutoff `z`, length
`T`, and modulus `q`. -/
def primeError (K : ℕ) (z T : ℝ) (q : ℕ) :=
  log 4 * exp (-z) + (psi T - theta T) / T +
    (scale K / z + 2 * boxConstant * (log z / z)) +
    (scale K * ((2 * loss massConstant * mesh K + penalty q) * exp massConstant) +
      2 * scale K * (z * exp (-z))) +
    (4 * (1 / log (1 + mesh K) + 1) * scale K ^ 2 * boxLoss z q +
      2 * scale K * (mesh K * countConstant + (countConstant + 2) * (z * exp (-z))))

private theorem normalized_pairs [NeZero q] {χ : AddChar (ZMod q) ℂ} (hχ : χ.IsPrimitive)
    (hT : 0 < T) (hz : 32 ≤ z) (he : log T = scale K * z)
    (hq : (q : ℝ) ≤ exp (3 * log T / 4)) :
    ‖∑ x ∈ pairs z T, pairWeight (fun n => χ n) x‖ ≤
      T * (4 * (1 / log (1 + mesh K) + 1) * scale K ^ 2 * boxLoss z q +
        2 * scale K * (mesh K * countConstant + (countConstant + 2) * (z * exp (-z)))) := by
  have hz' : 0 < z := by linarith
  have hl : 64 * z ≤ log T := he.symm ▸ mul_le_mul_of_nonneg_right (scale_ge K) hz'.le
  have hq' : q * exp z ≤ T := by
    refine (mul_le_mul_of_nonneg_right hq (exp_pos _).le).trans ?_
    rw [← exp_add, ← le_log_iff_exp_le hT]
    linarith
  have h := pairs_bound hχ hz hT (by linarith) hq' (mesh_pos K) (mesh_le K)
  refine h.trans ?_
  rw [he, mul_div_cancel_right₀ _ hz'.ne', mul_add T]
  refine add_le_add le_rfl ?_
  have hc : 0 ≤ countConstant + 2 := by linarith [countConstant_pos]
  have hs := mul_le_mul_of_nonneg_left (exp_small hT (by linarith : 4 * z + z ≤ log T)) hc
  have hp := scale_pos K
  refine (mul_le_mul_of_nonneg_right (add_le_add le_rfl hs) (by positivity)).trans_eq ?_
  field_simp

/-- For a primitive additive character modulo positive `q`, suppose `T > 0`, `z ≥ 32`,
`log T = scale K * z`, and `q ≤ exp (3 * log T / 4)`. The norm of its logarithm-weighted sum over
primes up to `T`, divided by `T`, is at most `primeError K z T q`. -/
theorem prime_estimate [NeZero q] {χ : AddChar (ZMod q) ℂ} (hχ : χ.IsPrimitive)
    (hT : 0 < T) (hz : 32 ≤ z) (he : log T = scale K * z)
    (hq : (q : ℝ) ≤ exp (3 * log T / 4)) :
    ‖primeSum T (fun n => χ n) / T‖ ≤ primeError K z T q := by
  have hz' : 0 < z := by linarith
  have hl : 64 * z ≤ log T := he.symm ▸ mul_le_mul_of_nonneg_right (scale_ge K) hz'.le
  have hT' := (le_log_iff_exp_le hT).mp (show z ≤ log T by linarith)
  have ha := log_approx hz hT' (f := fun n => χ n) (fun _ => (AddChar.norm_apply _ _).le)
  rw [norm_div, Complex.norm_of_nonneg hT.le, div_le_iff₀ hT, mul_comm (primeError ..)]
  refine ha.trans ?_
  have hs := (theta_le_log4_mul_x (exp_pos z).le).trans
    (mul_le_mul_of_nonneg_left (exp_small hT (by linarith : z + z ≤ log T))
      (log_nonneg (by norm_num)))
  have hr := (rough_phase hχ (by linarith : 2 ≤ z) K ⌊T⌋₊).trans
    (add_le_add (mul_le_mul_of_nonneg_right (Nat.floor_le hT.le)
      (show 0 ≤ (2 * loss massConstant * (1 / 4) ^ K + penalty q) * (exp massConstant / z) by
        have := penalty_nonneg q
        unfold loss majorant
        positivity)) (rounding_bound hT hz he hq))
  have hb := normalized_pairs hχ hT hz he hq
  unfold primeError
  rw [mul_add T, mul_add T (_ + _ + _), mul_add T (_ + _), mul_add T (log 4 * _)]
  refine add_le_add (add_le_add (add_le_add (add_le_add
    (hs.trans_eq (by ring)) (by rw [mul_div_cancel₀ _ hT.ne'])) ?_)
    ((mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ log T)).trans_eq ?_)) hb
  · rw [he]
    apply le_of_eq
    field_simp
  · rw [he]
    unfold mesh
    field_simp

end MetaMathlibExt.SemigroupPrimes
