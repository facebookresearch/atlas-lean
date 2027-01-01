/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SemigroupPrimes.RoughCounts
import MathlibExt.Analysis.Fourier.FiniteAbelianUncertainty
import Mathlib.Algebra.Order.Chebyshev

/-!
# A finite bilinear estimate

For a primitive additive character modulo positive `q`, finite supports, and
a weight bounded in norm on the first support, use the maximum number of points
in any residue class on each side. Cauchy–Schwarz removes the weight and
Plancherel on the residue group controls the second moment.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SemigroupPrimes

open Finset
open MathlibExt.Analysis.Fourier.FiniteAbelianDFTWanted
open MathlibExt.Analysis.Fourier.FiniteAbelianUncertainty

variable {q : ℕ} [NeZero q] {ψ : AddChar (ZMod q) ℂ} {s t : Finset ℕ} {A B L : ℝ}

/-- For a primitive character modulo a positive integer, restrict
`sum_norm_sq_dftFun` to the distinct multiplicative shifts of this character. -/
private theorem moment (hψ : ψ.IsPrimitive) (b : ZMod q → ℂ) :
    ∑ r, ‖∑ y, ψ (r * y) * b y‖ ^ 2 ≤ (q : ℝ) * ∑ y, ‖b y‖ ^ 2 := by
  classical
  have h := sum_norm_sq_dftFun b
  rw [ZMod.card] at h
  rw [← h]
  change ∑ r, ‖dftFun b (ψ.mulShift r)‖ ^ 2 ≤ _
  rw [← sum_image (f := fun χ => ‖dftFun b χ‖ ^ 2)
    (AddChar.to_mulShift_inj_of_isPrimitive hψ).injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)

private theorem fiber_sum (s : Finset ℕ) (f : ZMod q → ℂ) :
    ∑ m ∈ s, f m = ∑ y, f y * (fiber s y).card := by
  rw [← sum_fiberwise s (fun n : ℕ => (n : ZMod q))]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun n hn => congrArg f (mem_filter.mp hn).2

private theorem fiber_moment (ht : ∀ y : ZMod q, ((fiber t y).card : ℝ) ≤ B) :
    ∑ y : ZMod q, ‖((fiber t y).card : ℂ)‖ ^ 2 ≤ B * t.card := by
  have he : (∑ y : ZMod q, ((fiber t y).card : ℝ)) = t.card := by
    simpa only [fiber, sum_const, nsmul_eq_mul, mul_one] using
      sum_fiberwise t (fun n : ℕ => (n : ZMod q)) (fun _ => (1 : ℝ))
  rw [← he, mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [Complex.norm_natCast, sq]
  exact mul_le_mul_of_nonneg_right (ht y) (by positivity)

private theorem second_moment (hψ : ψ.IsPrimitive)
    (hs : ∀ x : ZMod q, ((fiber s x).card : ℝ) ≤ A)
    (ht : ∀ y : ZMod q, ((fiber t y).card : ℝ) ≤ B) :
    ∑ n ∈ s, ‖∑ m ∈ t, ψ ↑(n * m)‖ ^ 2 ≤ A * (q * (B * t.card)) := by
  let g (x : ZMod q) := ∑ y : ZMod q, ψ (x * y) * ((fiber t y).card : ℂ)
  have he (n : ℕ) : ∑ m ∈ t, ψ ↑(n * m) = g n := by
    simp only [Nat.cast_mul]
    exact fiber_sum t (fun y => ψ ((n : ZMod q) * y))
  have ha : 0 ≤ A := (Nat.cast_nonneg _).trans (hs 0)
  simp_rw [he]
  refine le_trans (b := A * ∑ x, ‖g x‖ ^ 2) ?_ (mul_le_mul_of_nonneg_left
    ((moment hψ _).trans (mul_le_mul_of_nonneg_left (fiber_moment ht) (by positivity))) ha)
  rw [← sum_fiberwise s (fun n : ℕ => (n : ZMod q)), mul_sum]
  refine sum_le_sum fun x _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hs x) (sq_nonneg ‖g x‖))
  rw [← nsmul_eq_mul, ← sum_const]
  exact le_of_eq (sum_congr rfl fun n hn => by rw [(mem_filter.mp hn).2])

/-- Let `ψ` be a primitive additive character of positive modulus `q`.
If each residue class contains at most `A` elements of `s` and `B` of `t`,
and `‖f‖ ≤ L` on `s`, the squared bilinear sum is bounded by
`L² |s| |t| q A B`. -/
theorem bilinear (hψ : ψ.IsPrimitive)
    (hs : ∀ x : ZMod q, ((fiber s x).card : ℝ) ≤ A)
    (ht : ∀ y : ZMod q, ((fiber t y).card : ℝ) ≤ B)
    {f : ℕ → ℂ} (hf : ∀ n ∈ s, ‖f n‖ ≤ L) :
    ‖∑ n ∈ s, f n * ∑ m ∈ t, ψ ↑(n * m)‖ ^ 2 ≤
      L ^ 2 * s.card * t.card * (q * A * B) := by
  let g (n : ℕ) := ∑ m ∈ t, ψ ↑(n * m)
  have hl : ∑ n ∈ s, ‖f n‖ ^ 2 ≤ L ^ 2 * s.card := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) (hf n hn) _
  calc
    _ ≤ (∑ n ∈ s, ‖f n * g n‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ = (∑ n ∈ s, ‖f n‖ * ‖g n‖) ^ 2 := by simp_rw [norm_mul]
    _ ≤ (∑ n ∈ s, ‖f n‖ ^ 2) * ∑ n ∈ s, ‖g n‖ ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ _ := (mul_le_mul hl (second_moment hψ hs ht) (by positivity)
      (by positivity)).trans_eq (by ring)

end MetaMathlibExt.SemigroupPrimes
