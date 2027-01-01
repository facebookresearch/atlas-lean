/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Localization.Integral

/-!
# An integral norm bound for values of a linear form

The coefficients lie in one fixed finite extension of the rationals. Clearing their denominators
costs a constant, and the common denominator of the arguments enters with the full field degree.
-/

open Finset Module

namespace AutomaticDecimalTranscendence

variable {K ι : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K] [Fintype ι]

private theorem integral_norm (x : K) (hx : IsIntegral ℤ x) (hne : x ≠ 0) :
    1 ≤ |(Algebra.norm ℚ x : ℝ)| := by
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hx)
  have hm' : m ≠ 0 := by
    intro h
    rw [h, map_zero] at hm
    exact (Algebra.norm_ne_zero_iff.mpr hne) hm.symm
  rw [← hm]
  change 1 ≤ |((m : ℚ) : ℝ)|
  push_cast
  exact_mod_cast Int.one_le_abs hm'

omit [Fintype ι] in
private theorem clear_coefficients [Finite ι] (b : ι → K) :
    ∃ A : ℕ, A ≠ 0 ∧ ∀ i, IsIntegral ℤ ((A : K) * b i) := by
  classical
  let _ := Fintype.ofFinite ι
  have : Algebra.IsAlgebraic ℤ K := ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr
    (IsAlgebraic.of_finite ℚ x)⟩
  obtain ⟨a, ha, h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (univ.image b)
  refine ⟨a.natAbs, Int.natAbs_ne_zero.mpr ha, fun i => ?_⟩
  have hi := h (b i) (mem_image_of_mem b (mem_univ i))
  rw [zsmul_eq_mul] at hi
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases le_total 0 a with h₀ | h₀
  · rwa [abs_of_nonneg h₀]
  · rw [abs_of_nonpos h₀, Int.cast_neg, neg_mul]
    exact hi.neg

omit [FiniteDimensional ℚ K] in
private theorem scale_form (b : ι → K) (A : ℕ) (hA : ∀ i, IsIntegral ℤ ((A : K) * b i))
    (q : ι → ℚ) (d : ℕ) (hd : ∀ i, IsIntegral ℤ ((d : ℚ) * q i)) :
    IsIntegral ℤ (((A * d : ℕ) : K) * ∑ i, b i * (q i : K)) := by
  rw [Nat.cast_mul, Finset.mul_sum]
  refine IsIntegral.sum _ fun i _ => ?_
  rw [mul_mul_mul_comm]
  have h : IsIntegral ℤ (algebraMap ℚ K ((d : ℚ) * q i)) := (hd i).algebraMap
  change IsIntegral ℤ (((d : ℚ) * q i : ℚ) : K) at h
  rw [Rat.cast_mul, Rat.cast_natCast] at h
  exact (hA i).mul h

private theorem conjugate_bound (ρ : K →+* ℝ) (b : ι → K) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ι → ℚ, (∀ i, |(q i : ℝ)| ≤ B) →
      |(Algebra.norm ℚ (∑ i, b i * (q i : K)) : ℝ)| ≤ C * |ρ (∑ i, b i * (q i : K))| := by
  classical
  let σ : K →ₐ[ℚ] ℂ :=
    { Complex.ofRealHom.comp ρ with
      commutes' := fun r => by
        change Complex.ofRealHom (ρ (r : K)) = (r : ℂ)
        rw [map_ratCast, map_ratCast] }
  let T := (univ : Finset (K →ₐ[ℚ] ℂ)).erase σ
  let bound (τ : K →ₐ[ℚ] ℂ) := ∑ i, ‖τ (b i)‖ * B
  refine ⟨∏ τ ∈ T, bound τ, prod_nonneg fun τ _ =>
    sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) hB, fun q hq => ?_⟩
  let x := ∑ i, b i * (q i : K)
  have hτ (τ : K →ₐ[ℚ] ℂ) : ‖τ x‖ ≤ bound τ := by
    unfold x
    rw [map_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [map_mul, norm_mul, map_ratCast, Complex.norm_ratCast]
    exact mul_le_mul_of_nonneg_left (hq i) (norm_nonneg _)
  have hσ : ‖σ x‖ = |ρ x| := (Complex.norm_real (ρ x)).trans (Real.norm_eq_abs _)
  change |(Algebra.norm ℚ x : ℝ)| ≤ _
  rw [← Complex.norm_ratCast]
  change ‖algebraMap ℚ ℂ (Algebra.norm ℚ x)‖ ≤ _
  rw [Algebra.norm_eq_prod_embeddings, norm_prod, ← Finset.mul_prod_erase _ _ (mem_univ σ),
    hσ, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod₀ (fun τ _ => norm_nonneg _) fun τ _ => hτ τ) (abs_nonneg _)

/-- Let `K` be a finite extension of `ℚ` with real embedding `ρ`, and `b` a finite family in `K`.
For any nonnegative bound `B`, there is a nonnegative `C` such that whenever the rational tuple
`q` is bounded in absolute value by `B`, the positive natural `d` clears all its denominators,
and the linear form with coefficients `b` is nonzero, its absolute value under `ρ` times
`C * d^[K:ℚ]` is at least one. -/
public theorem integral_bound (ρ : K →+* ℝ) (b : ι → K) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ι → ℚ) (d : ℕ), d ≠ 0 → (∀ i, |(q i : ℝ)| ≤ B) →
      (∀ i, IsIntegral ℤ ((d : ℚ) * q i)) → (∑ i, b i * (q i : K)) ≠ 0 →
      1 ≤ C * (d : ℝ) ^ finrank ℚ K * |ρ (∑ i, b i * (q i : K))| := by
  obtain ⟨A, ha, hA⟩ := clear_coefficients b
  obtain ⟨C, hc, hC⟩ := conjugate_bound ρ b B hB
  refine ⟨(A : ℝ) ^ finrank ℚ K * C, by positivity, ?_⟩
  intro q d hd hq hi hne
  let x := ∑ i, b i * (q i : K)
  have h := integral_norm _ (scale_form b A hA q d hi)
    (mul_ne_zero (Nat.cast_ne_zero.mpr (mul_ne_zero ha hd)) hne)
  rw [map_mul, Algebra.norm_natCast] at h
  push_cast at h
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((A : ℝ) * d) ^ finrank ℚ K)] at h
  calc
    1 ≤ ((A : ℝ) * d) ^ finrank ℚ K * |(Algebra.norm ℚ x : ℝ)| := h
    _ ≤ ((A : ℝ) * d) ^ finrank ℚ K * (C * |ρ x|) :=
      mul_le_mul_of_nonneg_left (hC q hq) (by positivity)
    _ = _ := by rw [mul_pow]; unfold x; ring

end AutomaticDecimalTranscendence
