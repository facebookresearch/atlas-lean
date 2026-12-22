/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.StandardizedSelection
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Proportionality of log amounts

The sum and difference of two log amounts measure joint and relative variation, respectively.
Their normalized variance contrast is the symmetric proportionality coefficient of Erb and
Notredame, *How should we measure proportionality on relative gene expression data?*,
Theory in Biosciences 135 (2016), equations (1)–(2) and Proposition 1,
<https://doi.org/10.1007/s12064-015-0220-8>. The coefficient has a statistical interpretation
under a probability law for square-integrable variables whose variances have positive sum.
Its extreme values characterize almost-sure relationships, not pointwise identities on null sets.
In Proposition 1(iii) the transformed slope is the square root of a variance ratio: the ratio,
not its square root as in intermediate terms of appendix equation (16), enters the identities.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For real functions `A` and `B` and any measure, the difference between the variances of
`A + B` and `A - B`, divided by their sum. On a probability space this is the statistical
proportionality coefficient for square-integrable logs with `Var(A) + Var(B) > 0`. When both
variances vanish, division is totalized to zero; that value has no statistical interpretation. -/
noncomputable def proportionality (μ : Measure Ω) (A B : Ω → ℝ) : ℝ :=
  (Var[A + B; μ] - Var[A - B; μ]) / (Var[A + B; μ] + Var[A - B; μ])

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {A B : Ω → ℝ}

/-- For square-integrable real variables `A` and `B` on a probability space, the variance
contrast equals twice their covariance divided by the sum of their variances (equation (2)). The
equality also holds when both variances vanish, by totalized division; neither side then
represents a statistical coefficient. -/
theorem proportionality_covariance_formula (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) :
    proportionality μ A B = 2 * cov[A, B; μ] / (Var[A; μ] + Var[B; μ]) := by
  rw [proportionality, variance_add hA hB, variance_sub hA hB]
  convert (mul_div_mul_left (2 * cov[A, B; μ]) (Var[A; μ] + Var[B; μ])
    (two_ne_zero : (2 : ℝ) ≠ 0)) using 2 <;> ring

/-- Proposition 1(i): for square-integrable real variables on a probability space with
`U = Var(A) + Var(B) > 0`, the coefficient is `1 - Var(A - B) / U`. -/
theorem proportionality_eq_one_sub (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (h : 0 < Var[A; μ] + Var[B; μ]) : proportionality μ A B =
      1 - Var[A - B; μ] / (Var[A; μ] + Var[B; μ]) := by
  rw [proportionality_covariance_formula hA hB, variance_sub hA hB]
  field_simp [h.ne']
  ring

/-- For square-integrable real variables on a probability space with `U = Var(A) + Var(B) > 0`,
one plus their proportionality coefficient equals `Var(A + B) / U`. -/
theorem one_add_proportionality (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (h : 0 < Var[A; μ] + Var[B; μ]) : 1 + proportionality μ A B =
      Var[A + B; μ] / (Var[A; μ] + Var[B; μ]) := by
  rw [proportionality_covariance_formula hA hB, variance_add hA hB]
  field_simp [h.ne']
  ring

/-- For square-integrable real variables on a probability space whose variances have positive
sum, the proportionality coefficient belongs to the closed interval `[-1, 1]`. -/
theorem proportionality_mem_Icc (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (h : 0 < Var[A; μ] + Var[B; μ]) : proportionality μ A B ∈ Set.Icc (-1) 1 := by
  constructor
  · have := one_add_proportionality hA hB h
    linarith [div_nonneg (variance_nonneg (A + B) μ) h.le]
  · rw [proportionality_eq_one_sub hA hB h]
    linarith [div_nonneg (variance_nonneg (A - B) μ) h.le]

private theorem variance_zero_iff_constant {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    Var[X; μ] = 0 ↔ ∃ c : ℝ, ∀ᵐ ω ∂μ, X ω = c := by
  constructor
  · intro h
    exact ⟨_, ae_eq_integral_of_variance_eq_zero hX h⟩
  · rintro ⟨c, hc⟩
    rw [variance_congr (Y := fun _ ↦ c) hc, ← covariance_self aemeasurable_const,
      covariance_const_left]

/-- Let `A` and `B` be square-integrable logs on a probability space with `Var(A) + Var(B) > 0`.
Their proportionality coefficient is `1` if and only if there is a real constant `c` such that
`A - B = c` almost surely. -/
theorem proportionality_eq_one_iff (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (h : 0 < Var[A; μ] + Var[B; μ]) : proportionality μ A B = 1 ↔
      ∃ c : ℝ, ∀ᵐ ω ∂μ, A ω - B ω = c := by
  change proportionality μ A B = 1 ↔ ∃ c : ℝ, ∀ᵐ ω ∂μ, (A - B) ω = c
  rw [← variance_zero_iff_constant (hA.sub hB), proportionality_eq_one_sub hA hB h]
  constructor
  · intro he
    have hz : Var[A - B; μ] / (Var[A; μ] + Var[B; μ]) = 0 := by linarith
    exact (div_eq_zero_iff.mp hz).resolve_right h.ne'
  · intro he
    simp [he]

/-- Let `A` and `B` be square-integrable logs on a probability space with `Var(A) + Var(B) > 0`.
Their proportionality coefficient is `-1` if and only if there is a real constant `c` such that
`A + B = c` almost surely. -/
theorem proportionality_eq_neg_one_iff (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (h : 0 < Var[A; μ] + Var[B; μ]) : proportionality μ A B = -1 ↔
      ∃ c : ℝ, ∀ᵐ ω ∂μ, A ω + B ω = c := by
  change proportionality μ A B = -1 ↔ ∃ c : ℝ, ∀ᵐ ω ∂μ, (A + B) ω = c
  rw [← variance_zero_iff_constant (hA.add hB)]
  have hs := one_add_proportionality hA hB h
  constructor
  · intro he
    have hz : Var[A + B; μ] / (Var[A; μ] + Var[B; μ]) = 0 := by linarith
    exact (div_eq_zero_iff.mp hz).resolve_right h.ne'
  · intro he
    rw [he, zero_div] at hs
    linarith

omit [IsProbabilityMeasure μ] in
/-- For positive variances, `x = √Var(A)` and `y = √Var(B)` are positive with `Var(A) = x²` and
`Var(B) = y²`; the slope `√(Var(B) / Var(A))` is `y / x` and the quotient `pearsonRatio μ A B` is
`cov(A, B) / (x y)`. -/
private theorem exists_sd_pair (hu : 0 < Var[A; μ]) (hv : 0 < Var[B; μ]) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ Var[A; μ] = x ^ 2 ∧ Var[B; μ] = y ^ 2 ∧
      √(Var[B; μ] / Var[A; μ]) = y / x ∧ pearsonRatio μ A B = cov[A, B; μ] / (x * y) :=
  ⟨√Var[A; μ], √Var[B; μ], Real.sqrt_pos.2 hu, Real.sqrt_pos.2 hv, (Real.sq_sqrt hu.le).symm,
    (Real.sq_sqrt hv.le).symm, Real.sqrt_div hv.le (Var[A; μ]), rfl⟩

/-- Proposition 1(ii): for square-integrable real variables on a probability space with both
variances positive, let `r` be their Pearson correlation and `β = √(Var(B) / Var(A))` their
unsigned standard deviation ratio. Then the proportionality coefficient is `2r / (β + 1/β)`. -/
theorem proportionality_pearson_formula (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hu : 0 < Var[A; μ]) (hv : 0 < Var[B; μ]) :
    let β := √(Var[B; μ] / Var[A; μ])
    proportionality μ A B = 2 * pearsonRatio μ A B / (β + 1 / β) := by
  dsimp only
  obtain ⟨x, y, hx, hy, hxA, hyB, hβ, hr⟩ := exists_sd_pair hu hv
  rw [proportionality_covariance_formula hA hB, hβ, hr, hxA, hyB]
  field_simp
  ring

/-- For square-integrable real variables on a probability space with both variances positive,
write `β = √(Var(B) / Var(A))` and let `r` denote their Pearson correlation. The asymmetric
statistic `Var(A - B) / Var(A)` equals `1 + β² - 2βr` (equation (1)). -/
theorem variance_sub_div_pearson_formula (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hu : 0 < Var[A; μ]) (hv : 0 < Var[B; μ]) :
    let β := √(Var[B; μ] / Var[A; μ])
    Var[A - B; μ] / Var[A; μ] = 1 + β ^ 2 - 2 * β * pearsonRatio μ A B := by
  dsimp only
  obtain ⟨x, y, hx, hy, hxA, hyB, hβ, hr⟩ := exists_sd_pair hu hv
  rw [variance_sub hA hB, hβ, hr, hxA, hyB]
  field_simp
  ring

/-- For square-integrable real variables on a probability space with `Var(A) > 0`, the asymmetric
quotient `Var(A - B) / Var(A)` equals `(1 - ρ)(1 + β²)`, where `ρ` is their proportionality
coefficient and `β = √(Var(B) / Var(A))`. The second variance may be zero. -/
theorem variance_sub_div_proportionality_formula (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hu : 0 < Var[A; μ]) :
    Var[A - B; μ] / Var[A; μ] = (1 - proportionality μ A B) *
      (1 + (√(Var[B; μ] / Var[A; μ])) ^ 2) := by
  have h := add_pos_of_pos_of_nonneg hu (variance_nonneg B μ)
  rw [Real.sq_sqrt (div_nonneg (variance_nonneg B μ) hu.le), proportionality_eq_one_sub hA hB h]
  field_simp
  ring

omit [IsProbabilityMeasure μ] in
/-- For any measure, put `s = Var(A + B)` and `T = Var(A - B) / s`. If `s > 0`, the normalized
variance contrast equals `(1 - T) / (1 + T)` (Proposition 1(iii)), including when `T = 0`. This
algebraic identity applies in particular to square-integrable logs under a probability law. -/
theorem proportionality_variance_ratio_formula (hs : 0 < Var[A + B; μ]) :
    let T := Var[A - B; μ] / Var[A + B; μ]
    proportionality μ A B = (1 - T) / (1 + T) := by
  dsimp only
  rw [proportionality, sub_div' hs.ne', add_div' _ _ _ hs.ne']
  simp [div_div_div_cancel_right₀, hs.ne']

omit [IsProbabilityMeasure μ] in
/-- For any measure, let `s = Var(A + B) > 0` and `T = Var(A - B) / s`. If also `T > 0`, the
normalized variance contrast equals `1 - 2 / (1 + 1/T)` (Proposition 1(iii)). Unlike the direct
variance-ratio formula, this reciprocal form excludes zero difference variance. -/
theorem proportionality_reciprocal_formula
    (hT : 0 < Var[A - B; μ] / Var[A + B; μ]) :
    let T := Var[A - B; μ] / Var[A + B; μ]
    proportionality μ A B = 1 - 2 / (1 + 1 / T) := by
  have hs : 0 < Var[A + B; μ] := by
    refine lt_of_le_of_ne (variance_nonneg _ _) fun h => ?_
    rw [← h, div_zero] at hT
    exact lt_irrefl _ hT
  rw [proportionality_variance_ratio_formula hs]
  dsimp only
  set T := Var[A - B; μ] / Var[A + B; μ]
  field_simp
  ring

/-- Proposition 1(iv): for square-integrable real variables on a probability space with
`U = Var(A) + Var(B) > 0`, the coefficient of their sum `A + B` and oriented difference `A - B`
equals `(Var(A) - Var(B)) / U`. Either transformed variance may vanish. -/
theorem proportionality_add_sub (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (h : 0 < Var[A; μ] + Var[B; μ]) :
    proportionality μ (A + B) (A - B) = (Var[A; μ] - Var[B; μ]) / (Var[A; μ] + Var[B; μ]) := by
  rw [proportionality_covariance_formula (hA.add hB) (hA.sub hB),
    covariance_add_left hA hB (hA.sub hB), covariance_sub_right hA hA hB,
    covariance_sub_right hB hA hB, covariance_self hA.aemeasurable,
    covariance_self hB.aemeasurable, covariance_comm B A, variance_add hA hB, variance_sub hA hB]
  have hd : 0 < Var[A; μ] + 2 * cov[A, B; μ] + Var[B; μ] +
      (Var[A; μ] - 2 * cov[A, B; μ] + Var[B; μ]) := by linarith
  field_simp
  ring

/-- For square-integrable real variables on a probability space with `Var(A) > 0`, put
`β = √(Var(B) / Var(A))`. The coefficient of `A + B` and `A - B`, in that orientation, is
`(1 - β²) / (1 + β²)` (Proposition 1(iv)), even when `Var(B) = 0`. -/
theorem proportionality_add_sub_slope_formula (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hu : 0 < Var[A; μ]) :
    let β := √(Var[B; μ] / Var[A; μ])
    proportionality μ (A + B) (A - B) = (1 - β ^ 2) / (1 + β ^ 2) := by
  have hv := variance_nonneg B μ
  have h := add_pos_of_pos_of_nonneg hu hv
  dsimp only
  rw [Real.sq_sqrt (div_nonneg hv hu.le), proportionality_add_sub hA hB h]
  field_simp

variable {X Y : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- If `exp (L ω) = Z ω` almost everywhere, then `L` is almost everywhere equal to a constant if
and only if `Z` is almost everywhere equal to a positive constant. -/
private theorem exists_ae_eq_const_iff_of_exp {L Z : Ω → ℝ}
    (hLZ : ∀ᵐ ω ∂μ, Real.exp (L ω) = Z ω) :
    (∃ c : ℝ, ∀ᵐ ω ∂μ, L ω = c) ↔ ∃ k : ℝ, 0 < k ∧ ∀ᵐ ω ∂μ, Z ω = k := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨Real.exp c, Real.exp_pos c, ?_⟩, fun ⟨k, _, hk⟩ ↦ ⟨Real.log k, ?_⟩⟩
  · filter_upwards [hLZ, hc] with ω hl he
    rw [← hl, he]
  · filter_upwards [hLZ, hk] with ω hl he
    rw [← he, ← hl, Real.log_exp]

/-- On a probability space, suppose `X` and `Y` are almost surely positive, their logarithms are
square-integrable, and `Var(log X) + Var(log Y) > 0`. The proportionality coefficient of their
logs is `1` if and only if there is a single `k > 0` such that `X / Y = k` almost surely. -/
theorem proportionality_log_eq_one_iff
    (hX : ∀ᵐ ω ∂μ, 0 < X ω) (hY : ∀ᵐ ω ∂μ, 0 < Y ω)
    (hA : MemLp (Real.log ∘ X) 2 μ) (hB : MemLp (Real.log ∘ Y) 2 μ)
    (h : 0 < Var[Real.log ∘ X; μ] + Var[Real.log ∘ Y; μ]) :
    proportionality μ (Real.log ∘ X) (Real.log ∘ Y) = 1 ↔
      ∃ k : ℝ, 0 < k ∧ ∀ᵐ ω ∂μ, X ω / Y ω = k := by
  refine (proportionality_eq_one_iff hA hB h).trans (exists_ae_eq_const_iff_of_exp ?_)
  filter_upwards [hX, hY] with ω hx hy
  simp only [Function.comp_apply, Real.exp_sub, Real.exp_log hx, Real.exp_log hy]

/-- On a probability space, suppose `X` and `Y` are almost surely positive, their logarithms are
square-integrable, and `Var(log X) + Var(log Y) > 0`. The proportionality coefficient of their
logs is `-1` if and only if there is a single `k > 0` such that `X * Y = k` almost surely. -/
theorem proportionality_log_eq_neg_one_iff
    (hX : ∀ᵐ ω ∂μ, 0 < X ω) (hY : ∀ᵐ ω ∂μ, 0 < Y ω)
    (hA : MemLp (Real.log ∘ X) 2 μ) (hB : MemLp (Real.log ∘ Y) 2 μ)
    (h : 0 < Var[Real.log ∘ X; μ] + Var[Real.log ∘ Y; μ]) :
    proportionality μ (Real.log ∘ X) (Real.log ∘ Y) = -1 ↔
      ∃ k : ℝ, 0 < k ∧ ∀ᵐ ω ∂μ, X ω * Y ω = k := by
  refine (proportionality_eq_neg_one_iff hA hB h).trans (exists_ae_eq_const_iff_of_exp ?_)
  filter_upwards [hX, hY] with ω hx hy
  simp only [Function.comp_apply, Real.exp_add, Real.exp_log hx, Real.exp_log hy]

omit [IsProbabilityMeasure μ] in
/-- For any measure, if the amounts `X`, `Y` and their shared divisor `Z` are almost everywhere
positive, then `log(X/Z) - log(Y/Z) = log(X/Y)` almost everywhere. No square-integrability
assumption is needed for this cancellation. -/
theorem log_sub_log_div_common {Z : Ω → ℝ} (hX : ∀ᵐ ω ∂μ, 0 < X ω)
    (hY : ∀ᵐ ω ∂μ, 0 < Y ω) (hZ : ∀ᵐ ω ∂μ, 0 < Z ω) :
    ∀ᵐ ω ∂μ, Real.log (X ω / Z ω) - Real.log (Y ω / Z ω) = Real.log (X ω / Y ω) := by
  filter_upwards [hX, hY, hZ] with ω hx hy hz
  rw [Real.log_div hx.ne' hz.ne', Real.log_div hy.ne' hz.ne', Real.log_div hx.ne' hy.ne']
  ring

/-- On a probability space, let `X` and `Y` be almost surely positive with square-integrable
logs. Dividing them by strictly positive deterministic constants, possibly different, preserves
the proportionality of their logs. The equality of totalized quotients holds even when both log
variances vanish, without assigning the value a statistical interpretation there. -/
theorem proportionality_log_div_const (hX : ∀ᵐ ω ∂μ, 0 < X ω) (hY : ∀ᵐ ω ∂μ, 0 < Y ω)
    (hA : MemLp (Real.log ∘ X) 2 μ) (hB : MemLp (Real.log ∘ Y) 2 μ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    proportionality μ (fun ω ↦ Real.log (X ω / a)) (fun ω ↦ Real.log (Y ω / b)) =
      proportionality μ (Real.log ∘ X) (Real.log ∘ Y) := by
  have hadd : (fun ω ↦ Real.log (X ω / a)) + (fun ω ↦ Real.log (Y ω / b)) =ᵐ[μ]
      fun ω ↦ ((Real.log ∘ X) + (Real.log ∘ Y)) ω - (Real.log a + Real.log b) := by
    filter_upwards [hX, hY] with ω hx hy
    simp only [Pi.add_apply, Function.comp_apply, Real.log_div hx.ne' ha.ne',
      Real.log_div hy.ne' hb.ne']
    ring
  have hsub : (fun ω ↦ Real.log (X ω / a)) - (fun ω ↦ Real.log (Y ω / b)) =ᵐ[μ]
      fun ω ↦ ((Real.log ∘ X) - (Real.log ∘ Y)) ω - (Real.log a - Real.log b) := by
    filter_upwards [hX, hY] with ω hx hy
    simp only [Pi.sub_apply, Function.comp_apply, Real.log_div hx.ne' ha.ne',
      Real.log_div hy.ne' hb.ne']
    ring
  rw [proportionality, proportionality, variance_congr hadd, variance_congr hsub,
    variance_sub_const (hA.add hB).aestronglyMeasurable,
    variance_sub_const (hA.sub hB).aestronglyMeasurable]

end ProbabilityTheory
