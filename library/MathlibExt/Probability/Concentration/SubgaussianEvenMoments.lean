/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Concentration.SubgaussianSquareMoment

/-!
# Even moments of sub-Gaussian variables

On a probability space, let `X` be sub-Gaussian with variance proxy `c`
(`ProbabilityTheory.HasSubgaussianMGF`). Then every even power `X ^ (2 k)` is integrable, and
its expectation is at most `√2 · k! · (4 c) ^ k`, and also at most
`√(e (2 k + 1)) · k! · (2 c) ^ k` (`HasSubgaussianMGF.integral_pow_two_mul_le`). Pinned Mathlib's
`HasSubgaussianMGF.memLp` gives the integrability but no bound.

## Implementation notes

`HasSubgaussianMGF.integral_pow_two_mul_le_div` is the bound for one scale: for `s > 0` with
`2 s c < 1`, `E[X ^ (2 k)] ≤ k! / (s ^ k √(1 - 2 s c))`. It follows from
`HasSubgaussianMGF.integral_exp_sq_le`, which bounds `E[exp (s X ^ 2)]` by `1 / √(1 - 2 s c)`,
and from `Real.pow_div_factorial_le_exp` applied pointwise to `s X ^ 2`. The two bounds of the
main theorem take `s = 1 / (4 c)` and `s = k / ((2 k + 1) c)`; the second uses
`(1 + 1 / (2 k)) ^ k ≤ √e`. For `c = 0` the variable vanishes almost everywhere.
-/

public section

open MeasureTheory Real
open scoped NNReal Nat

set_option autoImplicit false

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- One scale: for `s > 0` with `2 s c < 1`, `X ^ (2 k)` is integrable and
-- `E[X ^ (2 k)] ≤ k! / (s ^ k √(1 - 2 s c))`.
theorem HasSubgaussianMGF.integral_pow_two_mul_le_div {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c μ) {s : ℝ} (hs : 0 < s) (hsc : 2 * s * (c : ℝ) < 1) (k : ℕ) :
    Integrable (fun ω ↦ X ω ^ (2 * k)) μ ∧
      ∫ ω, X ω ^ (2 * k) ∂μ ≤ k ! / (s ^ k * √(1 - 2 * s * (c : ℝ))) := by
  obtain ⟨hint, hle⟩ := hX.integral_exp_sq_le hs.le hsc
  have hsk : 0 < s ^ k := pow_pos hs k
  -- Pointwise, `X ^ (2 k) ≤ (k! / s ^ k) exp (s X ^ 2)`.
  have hpt : ∀ ω, X ω ^ (2 * k) ≤ k ! / s ^ k * exp (s * X ω ^ 2) := fun ω => by
    have h := pow_div_factorial_le_exp (s * X ω ^ 2) (mul_nonneg hs.le (sq_nonneg (X ω))) k
    rw [mul_pow, ← pow_mul, mul_comm 2 k, div_le_iff₀ (by positivity)] at h
    rw [mul_comm 2 k, div_mul_eq_mul_div, le_div_iff₀ hsk]
    linarith
  have hnn : ∀ ω, 0 ≤ X ω ^ (2 * k) := fun ω => by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
  have hint' : Integrable (fun ω ↦ k ! / s ^ k * exp (s * X ω ^ 2)) μ := hint.const_mul _
  have hpint : Integrable (fun ω ↦ X ω ^ (2 * k)) μ := by
    refine hint'.mono' (hX.aemeasurable.pow_const _).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn ω)]; exact hpt ω
  refine ⟨hpint, ?_⟩
  calc ∫ ω, X ω ^ (2 * k) ∂μ ≤ ∫ ω, k ! / s ^ k * exp (s * X ω ^ 2) ∂μ :=
        integral_mono hpint hint' hpt
    _ = k ! / s ^ k * ∫ ω, exp (s * X ω ^ 2) ∂μ := integral_const_mul _ _
    _ ≤ k ! / s ^ k * (1 / √(1 - 2 * s * (c : ℝ))) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = k ! / (s ^ k * √(1 - 2 * s * (c : ℝ))) := by rw [div_mul_div_comm, mul_one]

/-- **Even moments of a sub-Gaussian variable.** Let $\mu$ be a probability measure, let
$c \ge 0$, and let $X$ be a real random variable whose moment-generating function satisfies
$\mathbb{E}[e^{tX}] \le e^{c t^2 / 2}$ for every real $t$ (with $e^{tX}$ integrable). Then for
every natural number $k$, the even power $X^{2k}$ is integrable,
$$\mathbb{E}\big[X^{2k}\big] \le \sqrt{2}\; k!\; (4c)^k,$$
and
$$\mathbb{E}\big[X^{2k}\big] \le \sqrt{e\,(2k + 1)}\; k!\; (2c)^k,$$
where $k!$ is the factorial of $k$ and $e = \exp(1)$.

Source: derived here. -/
theorem HasSubgaussianMGF.integral_pow_two_mul_le {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c μ) (k : ℕ) :
    Integrable (fun ω ↦ X ω ^ (2 * k)) μ ∧
      ∫ ω, X ω ^ (2 * k) ∂μ ≤ √2 * k ! * (4 * (c : ℝ)) ^ k ∧
      ∫ ω, X ω ^ (2 * k) ∂μ ≤ √(exp 1 * (2 * k + 1)) * k ! * (2 * (c : ℝ)) ^ k := by
  rcases eq_or_ne c 0 with rfl | hc0
  · -- With proxy `0`, `X = 0` almost everywhere.
    have h0 : (fun ω ↦ X ω ^ (2 * k)) =ᵐ[μ] fun _ ↦ (0 : ℝ) ^ (2 * k) := by
      filter_upwards [hX.ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω
      simp [hω]
    have hint : Integrable (fun ω ↦ X ω ^ (2 * k)) μ := (integrable_const _).congr h0.symm
    rw [integral_congr_ae h0, integral_const, probReal_univ, one_smul]
    refine ⟨hint, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
        exact Real.one_le_sqrt.2 (by norm_num)
      · simp [zero_pow (by omega : 2 * k ≠ 0), zero_pow hk.ne']
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, Nat.cast_zero,
          zero_add]
        exact Real.one_le_sqrt.2 (by linarith [add_one_le_exp (1 : ℝ)])
      · simp [zero_pow (by omega : 2 * k ≠ 0), zero_pow hk.ne']
  have hc : (0 : ℝ) < c := by positivity
  -- First bound: the scale `s = 1 / (4 c)`.
  have h1 := hX.integral_pow_two_mul_le_div (s := 1 / (4 * c)) (by positivity)
    (by field_simp; norm_num) k
  refine ⟨h1.1, ?_, ?_⟩
  · have hsc : 1 - 2 * (1 / (4 * c)) * (c : ℝ) = 2⁻¹ := by field_simp; norm_num
    calc ∫ ω, X ω ^ (2 * k) ∂μ ≤ k ! / ((1 / (4 * c)) ^ k * √(1 - 2 * (1 / (4 * c)) * (c : ℝ))) :=
          h1.2
      _ = √2 * k ! * (4 * (c : ℝ)) ^ k := by
          rw [hsc, Real.sqrt_inv, one_div_pow]
          have h2 : (0 : ℝ) < √2 := by positivity
          field_simp
  -- Second bound: `k = 0` directly, and the scale `s = k / ((2 k + 1) c)` for `k ≥ 1`.
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [mul_zero, pow_zero, integral_const, probReal_univ, one_smul, Nat.factorial_zero,
      Nat.cast_one, mul_one, Nat.cast_zero, zero_add]
    exact Real.one_le_sqrt.2 (by linarith [add_one_le_exp (1 : ℝ)])
  have hkr : (0 : ℝ) < k := Nat.cast_pos.2 hk
  set s : ℝ := k / ((2 * k + 1) * c) with hs
  have hspos : 0 < s := by positivity
  have h2sc : 2 * s * (c : ℝ) = 2 * k / (2 * k + 1) := by rw [hs]; field_simp
  have h2 := hX.integral_pow_two_mul_le_div hspos (by
    rw [h2sc, div_lt_one (by positivity)]; linarith) k
  have hsc : 1 - 2 * s * (c : ℝ) = (2 * (k : ℝ) + 1)⁻¹ := by
    rw [h2sc]; field_simp; ring
  have hinv : 1 / s = 2 * c * (1 + 1 / (2 * k)) := by rw [hs]; field_simp
  -- `(1 + 1 / (2 k)) ^ k ≤ √e`.
  have hpow : (1 + 1 / (2 * (k : ℝ))) ^ k ≤ √(exp 1) := by
    calc (1 + 1 / (2 * (k : ℝ))) ^ k ≤ exp (1 / (2 * k)) ^ k := by
          gcongr
          linarith [add_one_le_exp (1 / (2 * (k : ℝ)))]
      _ = √(exp 1) := by
          rw [← exp_nat_mul, ← exp_half]; congr 1; field_simp
  calc ∫ ω, X ω ^ (2 * k) ∂μ ≤ k ! / (s ^ k * √(1 - 2 * s * (c : ℝ))) := h2.2
    _ = k ! * √(2 * k + 1) * (2 * c) ^ k * (1 + 1 / (2 * k)) ^ k := by
        have hs2 : s = 1 / (2 * c * (1 + 1 / (2 * k))) := by rw [← hinv, one_div_one_div]
        have hq : 0 < √(2 * (k : ℝ) + 1) := by positivity
        rw [hsc, Real.sqrt_inv, hs2, one_div_pow, mul_pow]
        field_simp
    _ ≤ k ! * √(2 * k + 1) * (2 * c) ^ k * √(exp 1) := by gcongr
    _ = √(exp 1 * (2 * k + 1)) * k ! * (2 * (c : ℝ)) ^ k := by
        rw [Real.sqrt_mul (exp_pos 1).le]; ring

end ProbabilityTheory
