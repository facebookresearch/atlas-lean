/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleClosingRatio

/-!
# Uniform estimates for the closing constants of Oesterlé's proof

Let `M` be a real number. For a fundamental discriminant `-d` with `d > 4`, its Gauss class number
`h = h(-d)`, Oesterlé's parameter `U = (√d/2)^{1/m}` with `m = oesterleM h`, `V = (d/4)^{1/h}` and
a set `P` of at most `log₂ h + 1` primes, seven quantities of §3.5 of Oesterlé's exposé tend to `0`
as `λ → +∞`, uniformly in `d`, `h` and `P` subject to `d ≥ e^{λh}`.

## Proof

Six of the bounds are `MetaMathlibExt.exists_closingErrorTerms_le`, whose hypotheses `h ≥ 1` and
`1 ≤ m ≤ √(h/2) + 1` are `MetaMathlibExt.OesterleFundamentalIdentity.exists_closingPrimes_bounds`.
The bound for `(1 + U^{-1/2})^{2 log₂ h} - 1` follows from that for
`(h/√U)(|log(dM/U)| + 3)⁴`
(`MetaMathlibExt.OesterleFundamentalIdentity.one_add_rpow_neg_half_rpow_sub_one_le`), and the
logarithm of the product `∏_{p ∈ P} (1 - p^{-1/4})^{-2}`, which is at least `1`, is at most the
product.

## Main results

* `MetaMathlibExt.OesterleFundamentalIdentity.exists_closingErrorTerms_le_of_fundamental`.
* `MetaMathlibExt.OesterleFundamentalIdentity.exists_closingErrorTerms_le_of_fundamental_of_pos`:
  the same for `M > 0`.
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

open Real

/-- **Uniform estimates for the closing constants.** Let `M` be a real number. For a fundamental
discriminant `-d` with `d > 4`, let `h = h(-d)` be its Gauss class number, let
`U = (√d/2)^{1/m}` with `m = oesterleM h` be Oesterlé's parameter (`oesterleU d h`), let
`V = (d/4)^{1/h}`, and let `P` be a finite set of primes with at most `log₂ h + 1` elements. Then,
as `λ → +∞`, uniformly in `d`, `h` and `P` subject to `d ≥ e^{λh}`, the quantities

$$\frac hU,\quad \frac h{\sqrt U}\Bigl(\Bigl|\log\frac{dM}U\Bigr| + 3\Bigr)^4,\quad
  \frac h{\sqrt d},\quad V^{-1/4}\log V,\quad (1 + U^{-1/2})^{2\log_2 h} - 1,$$

$$(\log d)^{-1}\log\prod_{p \in P}(1 - p^{-1/4})^{-2}\quad\text{and}\quad
  (\log d)^{-1}\sum_{p \in P}\frac{p^{-1/2}\log p}{1 - p^{-1}}$$

tend to `0`: for every `ε > 0` there is `λ₀` such that each of them has absolute value at most
`ε` whenever `λ ≥ λ₀` and `d ≥ e^{λh}`. Oesterlé takes `M > 0`; the statement holds for every
real `M`, with Lean's `Real.log`, for which `log 0 = 0` and `log x = log |x|`.

Source: Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire
Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.5, pp. 318–319
(`U`, `V`, `P(d)`, `α₁`–`α₆`; « on vérifie aisément », p. 319); the seven estimates are derived
here. -/
theorem exists_closingErrorTerms_le_of_fundamental (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ lam₀ : ℝ, ∀ lam : ℝ, lam₀ ≤ lam → ∀ (d : ℕ) (P : Finset ℕ),
      ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-(d : ℤ)) →
      4 < d → (∀ p ∈ P, p.Prime) →
      let h : ℕ := gaussClassNumber (-(d : ℤ))
      let U : ℝ := oesterleU d h
      let V : ℝ := ((d : ℝ) / 4) ^ (1 / (h : ℝ))
      (P.card : ℝ) ≤ logb 2 h + 1 → exp (lam * h) ≤ d →
      |h / U| ≤ ε ∧ |h / √U * (|log (d * M / U)| + 3) ^ 4| ≤ ε ∧ |h / √(d : ℝ)| ≤ ε ∧
      |V ^ (-(1 / 4) : ℝ) * log V| ≤ ε ∧
      |(1 + U ^ (-(1 / 2) : ℝ)) ^ (2 * logb 2 (h : ℝ)) - 1| ≤ ε ∧
      |(log d)⁻¹ * log (∏ p ∈ P, ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹)| ≤ ε ∧
      |(log d)⁻¹ * ∑ p ∈ P, (p : ℝ) ^ (-(1 / 2) : ℝ) * log p / (1 - (p : ℝ)⁻¹)| ≤ ε := by
  -- Run the six estimates with `min ε 1`, so that the bound for `(1 + U^{-1/2})^{2 log₂ h} - 1`,
  -- which needs `ε ≤ 1`, also applies.
  obtain ⟨lam₁, H⟩ := exists_closingErrorTerms_le M (lt_min hε one_pos)
  obtain ⟨C, -, HC⟩ := exists_closingPrimes_bounds
  refine ⟨lam₁, ?_⟩
  intro lam hlam d P hD hd4 hP h U V hcard hd
  obtain ⟨hh, -, hm1, hm2, -⟩ := HC d hD
  have hεε : min ε 1 ≤ ε := min_le_left _ _
  have hε1 : min ε 1 ≤ 1 := min_le_right _ _
  have hd1 : exp (lam₁ * h) ≤ d :=
    (exp_le_exp.2 (mul_le_mul_of_nonneg_right hlam (Nat.cast_nonneg _))).trans hd
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H d (oesterleM h) h P hh hm1 hm2 hP hcard hd1
  have hU0 : 0 < U := one_pos.trans ((oesterleM_spec h).2.2.1 d hd4).1
  have hlogd : 0 < log d := log_pos (by exact_mod_cast (by omega : 1 < d))
  -- Every factor `(1 - p^{-1/4})^{-2}` is at least `1`, so the product is.
  have hX : 1 ≤ ∏ p ∈ P, ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹ := by
    refine Finset.one_le_prod₀ fun p hp => ?_
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (hP p hp).one_lt
    have hx0 : 0 < (p : ℝ) ^ (-(1 / 4) : ℝ) := rpow_pos_of_pos (by linarith) _
    have hx1 : (p : ℝ) ^ (-(1 / 4) : ℝ) < 1 := rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num)
    rw [one_le_inv₀ (pow_pos (by linarith) 2)]
    exact pow_le_one₀ (by linarith) (by linarith)
  refine ⟨h1.trans hεε, h2.trans hεε, h3.trans hεε, h4.trans hεε,
    (one_add_rpow_neg_half_rpow_sub_one_le (U := U) (L := log (d * M / U)) hh hU0 hε1 h2).trans
      hεε, ?_, h6.trans hεε⟩
  -- `0 ≤ log X ≤ X` for the product `X ≥ 1`.
  have hli : 0 ≤ (log d)⁻¹ := inv_nonneg.2 hlogd.le
  calc |(log d)⁻¹ * log (∏ p ∈ P, ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹)|
      = (log d)⁻¹ * log (∏ p ∈ P, ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹) :=
        abs_of_nonneg (mul_nonneg hli (log_nonneg hX))
    _ ≤ (log d)⁻¹ * ∏ p ∈ P, ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (log_le_self (by linarith)) hli
    _ ≤ |(log d)⁻¹ * ∏ p ∈ P, ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹| := le_abs_self _
    _ ≤ ε := h5.trans hεε

/-- **Uniform estimates for the closing constants, for `M > 0`.** Let `M > 0`. For a fundamental
discriminant `-d` with `d > 4`, let `h = h(-d)` be its Gauss class number, let
`U = (√d/2)^{1/m}` with `m = oesterleM h` be Oesterlé's parameter (`oesterleU d h`), let
`V = (d/4)^{1/h}`, and let `P` be a finite set of primes with at most `log₂ h + 1` elements. Then,
as `λ → +∞`, uniformly in `d`, `h` and `P` subject to `d ≥ e^{λh}`, the quantities

$$\frac hU,\quad \frac h{\sqrt U}\Bigl(\Bigl|\log\frac{dM}U\Bigr| + 3\Bigr)^4,\quad
  \frac h{\sqrt d},\quad V^{-1/4}\log V,\quad (1 + U^{-1/2})^{2\log_2 h} - 1,$$

$$(\log d)^{-1}\log\prod_{p \in P}(1 - p^{-1/4})^{-2}\quad\text{and}\quad
  (\log d)^{-1}\sum_{p \in P}\frac{p^{-1/2}\log p}{1 - p^{-1}}$$

tend to `0`: for every `ε > 0` there is `λ₀` such that each of them has absolute value at most
`ε` whenever `λ ≥ λ₀` and `d ≥ e^{λh}`. This is
`MetaMathlibExt.OesterleFundamentalIdentity.exists_closingErrorTerms_le_of_fundamental`, which
holds for every real `M`, applied to `M > 0`. -/
theorem exists_closingErrorTerms_le_of_fundamental_of_pos {M : ℝ} (_hM : 0 < M) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ lam₀ : ℝ, ∀ lam : ℝ, lam₀ ≤ lam → ∀ (d : ℕ) (P : Finset ℕ),
      ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-(d : ℤ)) →
      4 < d → (∀ p ∈ P, p.Prime) →
      let h : ℕ := gaussClassNumber (-(d : ℤ))
      let U : ℝ := oesterleU d h
      let V : ℝ := ((d : ℝ) / 4) ^ (1 / (h : ℝ))
      (P.card : ℝ) ≤ logb 2 h + 1 → exp (lam * h) ≤ d →
      |h / U| ≤ ε ∧ |h / √U * (|log (d * M / U)| + 3) ^ 4| ≤ ε ∧ |h / √(d : ℝ)| ≤ ε ∧
      |V ^ (-(1 / 4) : ℝ) * log V| ≤ ε ∧
      |(1 + U ^ (-(1 / 2) : ℝ)) ^ (2 * logb 2 (h : ℝ)) - 1| ≤ ε ∧
      |(log d)⁻¹ * log (∏ p ∈ P, ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹)| ≤ ε ∧
      |(log d)⁻¹ * ∑ p ∈ P, (p : ℝ) ^ (-(1 / 2) : ℝ) * log p / (1 - (p : ℝ)⁻¹)| ≤ ε :=
  exists_closingErrorTerms_le_of_fundamental M hε

end OesterleFundamentalIdentity
end MetaMathlibExt
