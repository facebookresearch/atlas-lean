/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Notation

/-!
# Bounded truncations of a random variable

A centred random variable `ξ` of variance `1` is approximated in `L²`, to any precision, by a
bounded measurable function `g ∘ ξ` that is again centred of variance `1`: truncate `ξ` at a large
level `K`, recentre and renormalize (Tao, *Topics in Random Matrix Theory*, proof of
Theorem 2.4.2).
-/

@[expose] public section

namespace MathlibExt.Probability.WignerSemicircle

open MeasureTheory ProbabilityTheory Filter Topology

/-- The truncation `x ↦ x · 1{|x| ≤ K}` at level `K`. -/
private noncomputable def truncAt (K x : ℝ) : ℝ := if |x| ≤ K then x else 0

private theorem measurable_truncAt (K : ℝ) : Measurable (truncAt K) :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_id
    measurable_const

private theorem abs_truncAt_le_abs (K x : ℝ) : |truncAt K x| ≤ |x| := by
  unfold truncAt
  split_ifs <;> simp

private theorem abs_truncAt_le {K : ℝ} (hK : 0 ≤ K) (x : ℝ) : |truncAt K x| ≤ K := by
  unfold truncAt
  split_ifs with h
  · exact h
  · simpa using hK

private theorem mul_truncAt (K x : ℝ) : x * truncAt K x = truncAt K x ^ 2 := by
  unfold truncAt
  split_ifs <;> ring

private theorem sq_truncAt_le (K x : ℝ) : truncAt K x ^ 2 ≤ x ^ 2 := by
  unfold truncAt
  split_ifs <;> nlinarith [sq_nonneg x]

private theorem tendsto_truncAt (x : ℝ) :
    Tendsto (fun K : ℕ => truncAt K x) atTop (𝓝 x) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈|x|⌉₊] with K hK
  have h : |x| ≤ K := (Nat.le_ceil _).trans (Nat.cast_le.2 hK)
  simp [truncAt, h]

/-- **Bounded truncations.** Let `ξ` be a measurable, square-integrable random variable with
`𝔼 ξ = 0` and `𝔼 ξ² = 1`. For every `ε > 0` there are a measurable `g : ℝ → ℝ` bounded by some `B`
with `𝔼 g(ξ) = 0`, `𝔼 g(ξ)² = 1`, `(ξ - g(ξ))²` integrable and `𝔼 (ξ - g(ξ))² ≤ ε`. -/
theorem exists_bounded_truncation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hsq : Integrable (fun ω => ξ ω ^ 2) μ) (hmean : ∫ ω, ξ ω ∂μ = 0)
    (hvar : ∫ ω, ξ ω ^ 2 ∂μ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : ℝ → ℝ) (B : ℝ), Measurable g ∧ (∀ x, |g x| ≤ B) ∧
      ∫ ω, g (ξ ω) ∂μ = 0 ∧ ∫ ω, g (ξ ω) ^ 2 ∂μ = 1 ∧
      Integrable (fun ω => (ξ ω - g (ξ ω)) ^ 2) μ ∧
      ∫ ω, (ξ ω - g (ξ ω)) ^ 2 ∂μ ≤ ε := by
  have hξi : Integrable ξ μ := by
    refine (hsq.add (integrable_const 1)).mono' hξ.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    change |ξ ω| ≤ ξ ω ^ 2 + 1
    nlinarith [abs_nonneg (ξ ω), sq_abs (ξ ω), sq_nonneg (|ξ ω| - 1)]
  have hmeas : ∀ K : ℝ, Measurable fun ω => truncAt K (ξ ω) := fun K =>
    (measurable_truncAt K).comp hξ
  -- The mean `c K` and second moment `m2 K` of the truncation at level `K`.
  obtain ⟨c, hc_def⟩ : ∃ c : ℕ → ℝ, c = fun K : ℕ => ∫ ω, truncAt K (ξ ω) ∂μ := ⟨_, rfl⟩
  obtain ⟨m2, hm2_def⟩ : ∃ m2 : ℕ → ℝ, m2 = fun K : ℕ => ∫ ω, truncAt K (ξ ω) ^ 2 ∂μ := ⟨_, rfl⟩
  have hc : Tendsto c atTop (𝓝 0) := by
    rw [hc_def, ← hmean]
    exact tendsto_integral_of_dominated_convergence (fun ω => |ξ ω|)
      (fun K => (hmeas K).aestronglyMeasurable) hξi.abs
      (fun K => ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_truncAt_le_abs _ _)
      (ae_of_all _ fun ω => tendsto_truncAt (ξ ω))
  have hm2 : Tendsto m2 atTop (𝓝 1) := by
    rw [hm2_def, ← hvar]
    exact tendsto_integral_of_dominated_convergence (fun ω => ξ ω ^ 2)
      (fun K => ((hmeas K).pow_const 2).aestronglyMeasurable) hsq
      (fun K => ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact sq_truncAt_le _ _)
      (ae_of_all _ fun ω => (tendsto_truncAt (ξ ω)).pow 2)
  -- The variance `m2 K - c K ^ 2` tends to `1` and the error `2 - 2 m2 K / √(m2 K - c K ^ 2)`
  -- tends to `0`.
  have hv : Tendsto (fun K => m2 K - c K ^ 2) atTop (𝓝 1) := by
    simpa using hm2.sub (hc.pow 2)
  have hs : Tendsto (fun K => Real.sqrt (m2 K - c K ^ 2)) atTop (𝓝 1) := by
    simpa using hv.sqrt
  have hE : Tendsto (fun K => 2 - 2 * m2 K / Real.sqrt (m2 K - c K ^ 2)) atTop (𝓝 0) := by
    have := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).sub
      ((hm2.const_mul 2).div hs one_ne_zero)
    simpa using this
  obtain ⟨K, hvK, hEK⟩ := ((hv.eventually (eventually_gt_nhds one_pos)).and
    (hE.eventually (eventually_lt_nhds hε))).exists
  obtain ⟨v, hv_def⟩ : ∃ v, v = m2 K - c K ^ 2 := ⟨_, rfl⟩
  obtain ⟨s, hs_def⟩ : ∃ s, s = Real.sqrt v := ⟨_, rfl⟩
  rw [← hv_def] at hvK hEK
  rw [← hs_def] at hEK
  have hs0 : 0 < s := by rw [hs_def]; exact Real.sqrt_pos.2 hvK
  have hss : s ^ 2 = v := by rw [hs_def]; exact Real.sq_sqrt hvK.le
  have hcK : ∫ ω, truncAt K (ξ ω) ∂μ = c K := by rw [hc_def]
  have hmK : ∫ ω, truncAt K (ξ ω) ^ 2 ∂μ = m2 K := by rw [hm2_def]
  -- Integrability of the pieces.
  have hH : Integrable (fun ω => truncAt K (ξ ω)) μ :=
    hξi.abs.mono' (hmeas K).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_truncAt_le_abs _ _)
  have hH2 : Integrable (fun ω => truncAt K (ξ ω) ^ 2) μ :=
    hsq.mono' ((hmeas K).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact sq_truncAt_le _ _)
  have hcξ : Integrable (fun ω => c K * ξ ω) μ := hξi.const_mul _
  have h2cH : Integrable (fun ω => 2 * c K * truncAt K (ξ ω)) μ := hH.const_mul _
  have hPi : Integrable (fun ω => truncAt K (ξ ω) ^ 2 - c K * ξ ω) μ := hH2.sub hcξ
  have hQ'i : Integrable (fun ω => truncAt K (ξ ω) ^ 2 - 2 * c K * truncAt K (ξ ω)) μ :=
    hH2.sub h2cH
  have hQi : Integrable
      (fun ω => truncAt K (ξ ω) ^ 2 - 2 * c K * truncAt K (ξ ω) + c K ^ 2) μ :=
    hQ'i.add (integrable_const _)
  have hA1 : Integrable
      (fun ω => ξ ω ^ 2 - 2 / s * (truncAt K (ξ ω) ^ 2 - c K * ξ ω)) μ :=
    hsq.sub (hPi.const_mul _)
  have hA2 : Integrable
      (fun ω => v⁻¹ * (truncAt K (ξ ω) ^ 2 - 2 * c K * truncAt K (ξ ω) + c K ^ 2)) μ :=
    hQi.const_mul _
  -- The integrals of the pieces.
  have hP : ∫ ω, (truncAt K (ξ ω) ^ 2 - c K * ξ ω) ∂μ = m2 K := by
    rw [integral_sub hH2 hcξ, integral_const_mul, hmK, hmean, mul_zero, sub_zero]
  have hQ : ∫ ω, (truncAt K (ξ ω) ^ 2 - 2 * c K * truncAt K (ξ ω) + c K ^ 2) ∂μ = v := by
    rw [integral_add hQ'i (integrable_const _), integral_sub hH2 h2cH, integral_const_mul, hcK,
      hmK, integral_const, hv_def, probReal_univ, one_smul]
    ring
  have hpt : ∀ ω, (ξ ω - (truncAt K (ξ ω) - c K) / s) ^ 2 =
      ξ ω ^ 2 - 2 / s * (truncAt K (ξ ω) ^ 2 - c K * ξ ω) +
        v⁻¹ * (truncAt K (ξ ω) ^ 2 - 2 * c K * truncAt K (ξ ω) + c K ^ 2) := by
    intro ω
    have e : (ξ ω - (truncAt K (ξ ω) - c K) / s) ^ 2 =
        ξ ω ^ 2 - 2 / s * (ξ ω * truncAt K (ξ ω) - c K * ξ ω) +
          (s ^ 2)⁻¹ * (truncAt K (ξ ω) ^ 2 - 2 * c K * truncAt K (ξ ω) + c K ^ 2) := by
      ring
    rw [e, mul_truncAt, hss]
  refine ⟨fun x => (truncAt K x - c K) / s, (K + |c K|) / s,
    ((measurable_truncAt _).sub_const _).div_const _, fun x => ?_, ?_, ?_, ?_, ?_⟩
  · change |(truncAt K x - c K) / s| ≤ (K + |c K|) / s
    rw [abs_div, abs_of_pos hs0]
    refine div_le_div_of_nonneg_right ?_ hs0.le
    have h1 := abs_le.1 (abs_truncAt_le (Nat.cast_nonneg K) x)
    have h2 := neg_abs_le (c K)
    have h3 := le_abs_self (c K)
    exact abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · change ∫ ω, (truncAt K (ξ ω) - c K) / s ∂μ = 0
    rw [integral_div, integral_sub hH (integrable_const _), hcK, integral_const, probReal_univ,
      one_smul, sub_self, zero_div]
  · change ∫ ω, ((truncAt K (ξ ω) - c K) / s) ^ 2 ∂μ = 1
    have e : ∀ ω, ((truncAt K (ξ ω) - c K) / s) ^ 2 =
        v⁻¹ * (truncAt K (ξ ω) ^ 2 - 2 * c K * truncAt K (ξ ω) + c K ^ 2) := fun ω => by
      rw [div_pow, hss]
      ring
    simp_rw [e]
    rw [integral_const_mul, hQ, inv_mul_cancel₀ hvK.ne']
  · change Integrable (fun ω => (ξ ω - (truncAt K (ξ ω) - c K) / s) ^ 2) μ
    simp_rw [hpt]
    exact hA1.add hA2
  · change ∫ ω, (ξ ω - (truncAt K (ξ ω) - c K) / s) ^ 2 ∂μ ≤ ε
    simp_rw [hpt]
    rw [integral_add hA1 hA2, integral_sub hsq (hPi.const_mul _), integral_const_mul,
      integral_const_mul, hP, hQ, hvar, inv_mul_cancel₀ hvK.ne']
    calc _ = 2 - 2 * m2 K / s := by ring
      _ ≤ ε := hEK.le

end MathlibExt.Probability.WignerSemicircle
