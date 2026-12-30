/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DisjointUnitSums.ResidueCorrection
public import Mathlib.NumberTheory.Harmonic.Bounds
public import MathlibExt.NumberTheory.GreedyEgyptianNull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounding reciprocal sums by products

On the positive integers up to `N`, the mass of multiples of members of a
finite set is at most its mass times the `N`th harmonic number. When
`Y ≤ N`, the mass of repairs in this interval is at most the square of
that harmonic number divided by the label product. We use `unitFractionSum`
for the real mass, with the local name `weight` and the convention `1/0 = 0`.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.DisjointUnitSums

open EventuallyGreedyEgyptianUnderapproxErdosProblem206Wanted
  renaming unitFractionSum → weight
open Finset Real
open scoped Pointwise

variable {A B R U : Finset ℕ} {N T Y : ℕ} {σ : ℝ}

/-- Casting the rational reciprocal sum of a finite set of natural numbers to the reals gives its
real reciprocal sum, with `1/0 = 0` in both fields. -/
theorem cast_mass (A : Finset ℕ) : (mass A : ℝ) = weight A := by
  simp [mass, weight, one_div]

/-- For finite sets `A` and `B` of natural numbers, the reciprocal sum of the set of products `ab`
with `a ∈ A` and `b ∈ B` is at most the product of the two reciprocal sums, using `1/0 = 0`. -/
theorem weight_mul_le (A B : Finset ℕ) : weight (A * B) ≤ weight A * weight B := by
  have he : A * B = (A ×ˢ B).image (fun x => x.1 * x.2) := by
    ext n
    simp only [mem_mul, mem_image, Prod.exists, mem_product]
    grind
  rw [he, weight]
  refine (sum_image_le_of_nonneg (fun _ _ => by positivity)).trans_eq ?_
  simp only [sum_product, Nat.cast_mul, mul_inv, ← mul_sum, ← sum_mul, weight, one_div]

/-- If every member of `A ⊆ {1, …, N}` has a divisor in a finite set `B` of natural numbers, the
reciprocal sum of `A` is at most that of `B` times the `N`th harmonic number, using `1/0 = 0`. -/
theorem weight_multiples (hA : A ⊆ Icc 1 N) (hd : ∀ n ∈ A, ∃ d ∈ B, d ∣ n) :
    weight A ≤ weight B * harmonic N := by
  refine le_trans ?_ ((weight_mul_le B (Icc 1 N)).trans_eq ?_)
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro n hn
    obtain ⟨d, hd, k, rfl⟩ := hd n hn
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp (hA hn)
    have hk := Nat.le_of_dvd h₁ (dvd_mul_left k d)
    exact mul_mem_mul hd (mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (dvd_mul_left k d) h₁, hk.trans h₂⟩)
  simp [weight, harmonic_eq_sum_Icc, one_div]

/-- If `U ⊆ {1, …, N}` consists of corrections for `R, σ, T, B` at stages in `(T, Y]` with
`Y ≤ N`, its reciprocal sum is at most the square of the `N`th harmonic number divided by the
product of the elements of `B`, with division by zero giving zero. -/
theorem Repairs.weight_le (h : Repairs R σ T Y B U) (hu : U ⊆ Icc 1 N) (hy : Y ≤ N) :
    weight U ≤ (harmonic N : ℝ) ^ 2 / label B := by
  have hd (n) (hn : n ∈ U) : ∃ d ∈ Icc 1 N * ({label B} : Finset ℕ), d ∣ n := by
    obtain ⟨q, hq, p, a, d, _, _, _, _, rfl⟩ := h n hn
    obtain ⟨hl, hh⟩ := mem_Ioc.mp hq
    exact ⟨_, mul_mem_mul (mem_Icc.mpr ⟨by omega, hh.trans hy⟩) (mem_singleton_self _),
      dvd_mul_right _ _⟩
  have hh : 0 ≤ (harmonic N : ℝ) := by rw [harmonic_eq_sum_Icc]; positivity
  refine (weight_multiples hu hd).trans
    ((mul_le_mul_of_nonneg_right (weight_mul_le _ _) hh).trans_eq ?_)
  simp only [weight, sum_singleton, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast, one_div]
  rw [div_eq_mul_inv]
  ring

end MathlibExt.NumberTheory.DisjointUnitSums
