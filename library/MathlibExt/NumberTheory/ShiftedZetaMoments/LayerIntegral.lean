/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.Cover

/-!
# Integrating a single term of the cover

For `T > 1`, `b ≥ 4` and nonnegative weights, use a bound `R` on exponentiated finite
sums of prime costs at `log T`. An auxiliary factor with a block bound on disjoint
coordinates and logarithmic length at most `(log T)/32` contributes its logarithmic
mean-square bound to the cost. For `D ≥ 1` and `b² ≥ 512 (∑ β)² exp(2 (1024 D + 2))`,
the saving on an exceptional layer offsets the penalty for moving to the next level.
-/

public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Finset

variable {m : ℕ} {β α : Fin m → ℝ} {b : ℕ} {R T D : ℝ}

/-- Suppose `T > 1`, `b ≥ 4`, the weights are nonnegative, and `R` bounds the exponential
of every finite sum of prime costs at `log T`. If the auxiliary factor has a block bound
on coordinates disjoint from layers `i ≤ j < J`, with logarithmic length at most
`(log T)/32` and logarithmic mean-square bound `H`, the layer term is continuous and
its integral over `[T,2T]` is at most `5 T R exp(B+4) exp(64 D sᵢ⁴+H)`. -/
theorem integral_layerTerm (hβ : ∀ k, 0 ≤ β k) (hb : 4 ≤ b) (hT : 1 < T)
    (hR : ∀ S : Finset ℕ, Real.exp (∑ p ∈ S, primeCost β α (Real.log T) p) ≤ R)
    (J i : ℕ) (D B : ℝ) {S : Finset ℕ} {d H : ℝ} {f : ℝ → ℂ}
    (hf : BlockBound S d H f) (hd : d ≤ Real.log T / 32)
    (hs : Disjoint S ((Ico i J).biUnion (primeLayer b (Real.log T)))) :
    Continuous (layerTerm β α b (Real.log T) J D B i f) ∧
    (∫ t in T..2 * T, layerTerm β α b (Real.log T) J D B i f t) ≤
      Real.exp (64 * D * (blockSize b i : ℝ) ^ 4 + H) * (Real.exp (B + 4) * (5 * T * R)) := by
  have hL := Real.log_pos hT
  have h := hf.mul (layerProduct_bound hβ α hb hL J i) hs
  have ht : 0 < T := by linarith
  constructor
  · exact continuous_const.mul (h.continuous.norm.pow 2)
  · unfold layerTerm
    rw [intervalIntegral.integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (h.integral_le ht (by linarith))
      (Real.exp_pos _).le).trans ?_
    rw [Real.exp_add H]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hR ((Ico i J).biUnion (primeLayer b (Real.log T))))
        (by positivity : 0 ≤ 5 * T)) (Real.exp_pos _).le) (Real.exp_pos _).le)
    simp only [Real.exp_add]
    ring

/-- For nonnegative weights, `T > 1`, `D ≥ 1` and `b ≥ 4` satisfying
`512 (∑ β)² exp(2 (1024 D + 2)) ≤ b²`, let `R` bound the exponential of any finite
sum of prime costs at `log T`. The term for a failure at layer `j` with coefficient
level `i` is continuous and has integral at most `5 T R exp(B+4) exp(-2 sⱼ⁴)`
over `[T,2T]`. -/
theorem integral_failure (hβ : ∀ k, 0 ≤ β k) (hb : 4 ≤ b) (hT : 1 < T) (hD : 1 ≤ D)
    (hc : 512 * (∑ k, β k) ^ 2 * Real.exp (2 * (1024 * D + 2)) ≤ (b : ℝ) ^ 2)
    (hR : ∀ S : Finset ℕ, Real.exp (∑ p ∈ S, primeCost β α (Real.log T) p) ≤ R)
    (J j i : ℕ) (B : ℝ) :
    Continuous (layerTerm β α b (Real.log T) J D B (j + 1) (layerPower β α b (Real.log T) i j)) ∧
    (∫ t in T..2 * T, layerTerm β α b (Real.log T) J D B (j + 1)
      (layerPower β α b (Real.log T) i j) t) ≤
      Real.exp (-2 * (blockSize b j : ℝ) ^ 4) * (Real.exp (B + 4) * (5 * T * R)) := by
  have hb' : 0 < b := by omega
  have hL := Real.log_pos hT
  have hp := layerPower_bound hβ α hb' hL (by linarith : 1 ≤ 1024 * D + 2) hc i j
  have h := integral_layerTerm hβ hb hT hR J (j + 1) D B hp le_rfl (disjoint_later hb' hL j J)
  have he : 64 * D * (blockSize b (j + 1) : ℝ) ^ 4 +
      -(1024 * D + 2) * (blockSize b j : ℝ) ^ 4 = -2 * (blockSize b j : ℝ) ^ 4 := by
    simp only [blockSize, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rwa [he] at h

end MathlibExt.NumberTheory.ShiftedZetaMoments
