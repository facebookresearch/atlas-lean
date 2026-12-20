/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Privacy.Basic
public import CSLibExt.Crypto.Privacy.Renyi
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

/-!
# Zero-concentrated differential privacy

`Cslib.Crypto.Privacy.ZeroConcentratedDifferentiallyPrivate` defines zCDP for probability
mechanisms. Its privacy-loss characterization uses an extended moment integral and absolute
continuity on ordered distinct neighbouring row datasets.

## Main results

* `Cslib.Crypto.Privacy.zeroConcentratedDifferentiallyPrivate_iff_privacyLossMoment`:
  equivalence of zCDP and the privacy-loss moment bounds.

Bun and Steinke, *Concentrated Differential Privacy: Simplifications, Extensions, and
Lower Bounds*, TCC 2016, arXiv:1605.02065, Definitions 1.1, 1.2 and 2.1.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Cslib.Crypto.Privacy

open MathlibExt.InformationTheory.RenyiDivergence

/-- A probability mechanism is `ρ`-zero-concentrated differentially private when `ρ ≥ 0`
and its Rényi divergence is at most `ρ * α` on every ordered neighbouring pair, for every
real `α > 1` (Bun and Steinke, *Concentrated Differential Privacy: Simplifications,
Extensions, and Lower Bounds*, TCC 2016, arXiv:1605.02065, Definitions 1.1 and 1.2).
The divergence in `RenyiDifferentiallyPrivate` is infinite without absolute continuity.
Bun and Steinke, Definition 1.1, take datasets differing in one entry and define `ρ`-zCDP as
`(0, ρ)`-zCDP; here the neighbouring relation `Adj` is a parameter. -/
def ZeroConcentratedDifferentiallyPrivate {X Ω : Type*} [MeasurableSpace Ω]
    (Adj : X → X → Prop) (M : X → Measure Ω) [∀ x, IsProbabilityMeasure (M x)]
    (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∀ α : ℝ, 1 < α → RenyiDifferentiallyPrivate Adj M α (ρ * α)

private theorem privacyLossMoment_eq_renyiMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : μ ≪ ν) {α : ℝ} (hα : 1 < α) :
    (∫⁻ y, ENNReal.ofReal (Real.exp ((α - 1) * llr μ ν y)) ∂μ) =
      renyiMoment μ ν α := by
  rw [renyiMoment_of_ac hμν hα,
    ← lintegral_rnDeriv_mul hμν
      ((measurable_llr μ ν).const_mul (α - 1)).exp.ennreal_ofReal.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top μ ν] with y hy
  by_cases hz : μ.rnDeriv ν y = 0
  · simp [hz, ENNReal.zero_rpow_of_pos (lt_trans zero_lt_one hα)]
  · rw [llr, mul_comm (α - 1),
      ← Real.rpow_def_of_pos (ENNReal.toReal_pos hz hy.ne),
      ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hz hy.ne),
      ENNReal.ofReal_toReal hy.ne]
    calc μ.rnDeriv ν y * μ.rnDeriv ν y ^ (α - 1) =
        μ.rnDeriv ν y ^ (1 + (α - 1)) := by
          rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (sub_nonneg.mpr hα.le),
            ENNReal.rpow_one]
      _ = μ.rnDeriv ν y ^ α := by congr 1; ring

private theorem renyiDiv_le_iff_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) {α : ℝ} (hα : 1 < α) (b : ℝ) :
    renyiDiv μ ν α ≤ (b : EReal) ↔
      renyiMoment μ ν α ≤ ENNReal.ofReal (Real.exp ((α - 1) * b)) := by
  have ha : 0 < α - 1 := sub_pos.mpr hα
  rw [renyiDiv_of_one_lt hα, ← ENNReal.log_le_log_iff,
    ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  constructor
  · intro h
    have hh := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr ha.le)
    rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ ha.ne', EReal.coe_one, one_mul,
      ← EReal.coe_mul] at hh
    exact hh
  · intro h
    have hh := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_pos.mpr ha).le)
    simpa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ ha.ne'] using hh

/-- **Privacy-loss characterization of zCDP.** For probability mechanisms on row datasets,
`ρ`-zCDP is equivalent to `0 ≤ ρ` together with absolute continuity and
`E[exp ((α - 1) * Z)] ≤ exp ((α - 1) * α * ρ)` for every ordered neighbouring pair and
every real `α > 1`, where `Z = llr (M S) (M S')` is sampled under `M S`
(Bun and Steinke, *Concentrated Differential Privacy: Simplifications, Extensions, and
Lower Bounds*, TCC 2016, arXiv:1605.02065, Definitions 1.1, 1.2 and 2.1).
Here `hammingAdj S S'` together with `S ≠ S'` means exactly one differing entry.
Probability normalization is explicit. Absolute continuity preserves the infinite-divergence
case, and a nonnegative extended integral represents the expectation even when it diverges.
The bound is the Gaussian moment bound with mean `ρ` and variance `2 * ρ` only on this
one-sided range; no condition at negative moment parameters is asserted. -/
public theorem zeroConcentratedDifferentiallyPrivate_iff_privacyLossMoment
    {X Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : (Fin n → X) → Measure Ω) [∀ S, IsProbabilityMeasure (M S)] (ρ : ℝ) :
    ZeroConcentratedDifferentiallyPrivate
        (fun S S' ↦ hammingAdj S S' ∧ S ≠ S') M ρ ↔
      0 ≤ ρ ∧ ∀ ⦃S S' : Fin n → X⦄, hammingAdj S S' → S ≠ S' →
        M S ≪ M S' ∧ ∀ α : ℝ, 1 < α →
          (∫⁻ y, ENNReal.ofReal (Real.exp ((α - 1) * llr (M S) (M S') y)) ∂M S) ≤
            ENNReal.ofReal (Real.exp ((α - 1) * α * ρ))
    := by
  constructor
  · rintro ⟨hρ, h⟩
    refine ⟨hρ, fun S S' hSS' hne ↦ ?_⟩
    have hac : M S ≪ M S' := by
      by_contra hn
      have hb := (h 2 (by norm_num)).2.2 ⟨hSS', hne⟩
      rw [renyiDiv_of_not_ac hn] at hb
      exact (EReal.coe_lt_top (ρ * 2)).not_ge hb
    refine ⟨hac, fun α hα ↦ ?_⟩
    rw [privacyLossMoment_eq_renyiMoment (M S) (M S') hac hα]
    have hb := (renyiDiv_le_iff_moment (M S) (M S') hα (ρ * α)).mp
      ((h α hα).2.2 ⟨hSS', hne⟩)
    simpa [mul_assoc, mul_comm, mul_left_comm] using hb
  · rintro ⟨hρ, h⟩
    refine ⟨hρ, fun α hα ↦ ⟨mul_nonneg hρ (lt_trans zero_lt_one hα).le, hα, ?_⟩⟩
    rintro S S' ⟨hSS', hne⟩
    obtain ⟨hac, hb⟩ := h hSS' hne
    apply (renyiDiv_le_iff_moment (M S) (M S') hα (ρ * α)).mpr
    rw [← privacyLossMoment_eq_renyiMoment (M S) (M S') hac hα]
    simpa [mul_assoc, mul_comm, mul_left_comm] using hb α hα

end Cslib.Crypto.Privacy
