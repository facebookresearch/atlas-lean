/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.MellinInversePowerOfLinear

/-!
# Oesterlé's residue bound (3.4.7)

For `σ > 1/2` and `x > 0`, with `L = log x`, `∫_σ x^s s² (s - 1/2)^{-5} ds/(2πi)` is
`x^{1/2} (L²/2 + L³/6 + L⁴/96)` for `x ≥ 1` and `0` for `x ≤ 1`; it is at most
`x^{1/2} L² (L + 8)²/96`.

## Proof

`s² = (s - 1/2)² + (s - 1/2) + 1/4`, so the integrand is `x^s` times
`(s - 1/2)^{-3} + (s - 1/2)^{-4} + (s - 1/2)^{-5}/4`, and Lemme 1's values
(`MetaMathlibExt.mellinInv_inv_sub_pow_of_le_one`, `MetaMathlibExt.mellinInv_inv_sub_pow_of_one_le`)
evaluate each term. For `x ≥ 1` the bound exceeds the value by `x^{1/2} L²/6`; for `x < 1` the
value is `0`, so the bound exceeds it by `x^{1/2} L² (L + 8)²/96 ≥ 0`.
-/

@[expose] public section

namespace MetaMathlibExt

open Complex MeasureTheory
open scoped ComplexOrder

namespace OesterleResidueBoundSeven

-- `(1/(2π)) ∫ y^{-s} (s - 1/2)^{-m}`, Lemme 1's integral.
private noncomputable def Lm (σ y : ℝ) (m : ℕ) : ℂ :=
  mellinInv σ (fun s => ((s - ((1 / 2 : ℝ) : ℂ)) ^ m)⁻¹) y

-- Lemme 1's value at `y = 1/x` (for `m ≥ 2`): `x^{1/2} (log x)^{m-1}/(m-1)!` for `x ≥ 1`,
-- `0` for `x < 1`.
private theorem Lm_inv {σ : ℝ} (hσ : 1 / 2 < σ) {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 2 ≤ m) :
    Lm σ x⁻¹ m = ((if 1 ≤ x then √x * Real.log x ^ (m - 1) / (m - 1).factorial else 0 : ℝ) :
      ℂ) := by
  split_ifs with h1
  · rw [Lm, mellinInv_inv_sub_pow_of_le_one hm hσ (inv_pos.2 hx) (inv_le_one_of_one_le₀ h1),
      Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg h1), Real.inv_rpow hx.le,
      ← Real.rpow_neg hx.le, neg_neg, Real.sqrt_eq_rpow]
  · rw [Lm, mellinInv_inv_sub_pow_of_one_le hm hσ ((one_le_inv₀ hx).2 (not_le.1 h1).le),
      ofReal_zero]

end OesterleResidueBoundSeven

open OesterleResidueBoundSeven

/-- **Oesterlé's residue bound (3.4.7).** Let `σ > 1/2` and `x > 0`, and put `L = log x`. Then

$$\int_{\sigma-i\infty}^{\sigma+i\infty} x^s\,s^2 (s - \tfrac12)^{-5}\,\frac{ds}{2\pi i}$$

is real, equal to `x^{1/2} (L²/2 + L³/6 + L⁴/96)` for `x ≥ 1` and to `0` for `x ≤ 1`, and it is at
most `x^{1/2} L² (L + 8)²/96`.

Here the integral is Mathlib's `mellinInv σ (fun s => s ^ 2 * ((s - 1/2) ^ 5)⁻¹) x⁻¹` (Mathlib's
inverse Mellin transform is taken against `x^{-s}`), and `≤` is the order of `ComplexOrder`.

Source: recomputed; Oesterlé states (3.4.7) "en utilisant le théorème des résidus",
J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé
631, Astérisque 121–122 (1985), 309–323, §3.4, (3.4.7) (p. 317). -/
theorem mellinInv_sq_mul_inv_sub_half_pow_five {σ : ℝ} (hσ : 1 / 2 < σ) {x : ℝ} (hx : 0 < x) :
    mellinInv σ (fun s => s ^ 2 * ((s - 1 / 2) ^ 5)⁻¹) x⁻¹ =
        ((if 1 ≤ x then √x * (Real.log x ^ 2 / 2 + Real.log x ^ 3 / 6 + Real.log x ^ 4 / 96)
          else 0 : ℝ) : ℂ) ∧
      mellinInv σ (fun s => s ^ 2 * ((s - 1 / 2) ^ 5)⁻¹) x⁻¹ ≤
        ((√x * Real.log x ^ 2 * (Real.log x + 8) ^ 2 / 96 : ℝ) : ℂ) := by
  have hy : 0 < x⁻¹ := inv_pos.2 hx
  have hint := fun m (hm : 2 ≤ m) => integrable_cpow_mul_inv_sub_pow (m := m) hm hσ hy
  -- The decomposition of the integrand.
  have hsplit : ∀ t : ℝ, ((x⁻¹ : ℝ) : ℂ) ^ (-((σ : ℂ) + t * I)) •
      (((σ : ℂ) + t * I) ^ 2 * (((σ : ℂ) + t * I - 1 / 2) ^ 5)⁻¹) =
      ((x⁻¹ : ℝ) : ℂ) ^ (-((σ : ℂ) + t * I)) * (((σ : ℂ) + t * I - ((1 / 2 : ℝ) : ℂ)) ^ 3)⁻¹ +
      ((x⁻¹ : ℝ) : ℂ) ^ (-((σ : ℂ) + t * I)) * (((σ : ℂ) + t * I - ((1 / 2 : ℝ) : ℂ)) ^ 4)⁻¹ +
      1 / 4 * (((x⁻¹ : ℝ) : ℂ) ^ (-((σ : ℂ) + t * I)) *
        (((σ : ℂ) + t * I - ((1 / 2 : ℝ) : ℂ)) ^ 5)⁻¹) := by
    intro t
    have hne : (σ : ℂ) + t * I - ((1 / 2 : ℝ) : ℂ) ≠ 0 := fun h => by
      have := congrArg re h; simp at this; linarith
    rw [smul_eq_mul]
    push_cast at hne ⊢
    field_simp
    ring
  have hval : mellinInv σ (fun s => s ^ 2 * ((s - 1 / 2) ^ 5)⁻¹) x⁻¹ =
      Lm σ x⁻¹ 3 + Lm σ x⁻¹ 4 + 1 / 4 * Lm σ x⁻¹ 5 := by
    simp only [mellinInv, Lm]
    rw [integral_congr_ae (Filter.Eventually.of_forall hsplit),
      integral_add (by exact (hint 3 (by norm_num)).add (hint 4 (by norm_num)))
        (by exact (hint 5 (by norm_num)).const_mul _),
      integral_add (hint 3 (by norm_num)) (hint 4 (by norm_num)), integral_const_mul]
    simp only [smul_eq_mul, Complex.real_smul]
    ring
  have hres : mellinInv σ (fun s => s ^ 2 * ((s - 1 / 2) ^ 5)⁻¹) x⁻¹ =
      ((if 1 ≤ x then √x * (Real.log x ^ 2 / 2 + Real.log x ^ 3 / 6 + Real.log x ^ 4 / 96)
        else 0 : ℝ) : ℂ) := by
    rw [hval, Lm_inv hσ hx (by norm_num), Lm_inv hσ hx (by norm_num), Lm_inv hσ hx (by norm_num)]
    split_ifs
    · push_cast
      simp only [Nat.factorial]
      push_cast
      ring
    · simp
  refine ⟨hres, ?_⟩
  rw [hres, Complex.real_le_real]
  split_ifs with h1
  · have hL : 0 ≤ Real.log x := Real.log_nonneg h1
    have hs : 0 ≤ √x := Real.sqrt_nonneg x
    nlinarith [mul_nonneg hs (sq_nonneg (Real.log x))]
  · positivity

end MetaMathlibExt
