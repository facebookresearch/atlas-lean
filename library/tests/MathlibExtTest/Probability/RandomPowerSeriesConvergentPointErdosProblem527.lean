/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.PSeries
import Mathlib.Probability.Independence.InfinitePi
import MathlibExt.Probability.RandomPowerSeriesConvergentPointErdosProblem527

/-!
# Tests for the convergent points of random power series

The coefficients `1 / √(n (⌊log₂ n⌋ + 1))` satisfy both hypotheses: their squares have divergent
sum, by Cauchy condensation, and they are `o(1/√n)`. The theorem is applied to them for arbitrary
random signs, and for the coordinates of an infinite product of fair signs, which gives one
deterministic choice of signs.
-/

namespace MathlibExtTest.Probability.RandomPowerSeriesConvergentPointErdosProblem527

open Filter MeasureTheory ProbabilityTheory Topology
open MathlibExt.Probability.RandomSignSequenceShared
open MathlibExt.Probability.RandomPowerSeriesConvergentPointErdosProblem527Wanted

/-- The coefficient `1 / √(n (⌊log₂ n⌋ + 1))`. -/
private noncomputable def coeff (n : ℕ) : ℝ := √(1 / ((n : ℝ) * ((Nat.log 2 n : ℝ) + 1)))

private lemma coeff_sq (n : ℕ) : coeff n ^ 2 = 1 / ((n : ℝ) * ((Nat.log 2 n : ℝ) + 1)) :=
  Real.sq_sqrt (by positivity)

private lemma not_summable_coeff_sq : ¬ Summable fun n => coeff n ^ 2 := by
  simp_rw [coeff_sq]
  rw [← summable_condensed_iff_of_nonneg (fun n => by positivity)]
  · intro h
    have h1 : ∀ k : ℕ, (2 : ℝ) ^ k * (1 / (((2 ^ k : ℕ) : ℝ) * ((Nat.log 2 (2 ^ k) : ℝ) + 1))) =
        1 / ((k + 1 : ℕ) : ℝ) := by
      intro k
      rw [Nat.log_pow one_lt_two]
      push_cast
      field_simp
    simp_rw [h1] at h
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 h)
  · intro m n hm hmn
    have h1 : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have h2 : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    have h3 : (Nat.log 2 m : ℝ) ≤ Nat.log 2 n := Nat.cast_le.2 (Nat.log_mono_right hmn)
    gcongr

private lemma coeff_isLittleO : (fun n => coeff n) =o[atTop] fun n : ℕ => 1 / √(n : ℝ) := by
  have h1 : Tendsto (Nat.log 2) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (2 ^ b)).mono fun n hn =>
      Nat.le_log_of_pow_le one_lt_two hn
  have h2 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp h1).sqrt
  rw [Real.sqrt_zero] at h2
  have h3 : ∀ᶠ n : ℕ in atTop, 1 / √(n : ℝ) = 0 → coeff n = 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn h
    have h4 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    exact absurd h (by positivity)
  rw [Asymptotics.isLittleO_iff_tendsto' h3]
  refine h2.congr' ((eventually_ge_atTop 1).mono fun n hn => ?_)
  have h4 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h5 : (n : ℝ) * (1 / ((n : ℝ) * ((Nat.log 2 n : ℝ) + 1))) = 1 / ((Nat.log 2 n : ℝ) + 1) := by
    field_simp
  have h6 : coeff n = √(1 / ((n : ℝ) * ((Nat.log 2 n : ℝ) + 1))) := rfl
  change √(1 / ((Nat.log 2 n : ℝ) + 1)) = coeff n / (1 / √(n : ℝ))
  rw [h6, div_div_eq_mul_div, div_one, mul_comm _ √(n : ℝ), ← Real.sqrt_mul (Nat.cast_nonneg n),
    h5]

/-- For arbitrary random signs, `∑ εₙ zⁿ / √(n (⌊log₂ n⌋ + 1))` almost surely converges somewhere
on the unit circle. -/
example {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)] {ε : ℕ → Ω → ℝ}
    (h : IsRandomSignSequence ε) : ∀ᵐ ω, ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ L : ℂ, Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N, ((ε n ω * coeff n : ℝ) : ℂ) * z ^ n) atTop (𝓝 L) :=
  randomSeriesHasConvergentPoint_holds coeff not_summable_coeff_sq coeff_isLittleO Ω ε h

/-- The law of a fair sign. -/
private noncomputable def fair : Measure ℝ :=
  (1 / 2 : ENNReal) • Measure.dirac 1 + (1 / 2 : ENNReal) • Measure.dirac (-1)

private instance instIsProbabilityMeasureFair : IsProbabilityMeasure fair :=
  ⟨by simp [fair, ENNReal.inv_two_add_inv_two]⟩

private lemma fair_one : fair {1} = 1 / 2 := by
  have h : (-1 : ℝ) ∉ ({1} : Set ℝ) := by norm_num
  simp [fair, h]

private lemma ae_fair : ∀ᵐ x ∂fair, x = 1 ∨ x = -1 := by
  have h : MeasurableSet {x : ℝ | x = 1 ∨ x = -1} :=
    (measurableSet_singleton 1).union (measurableSet_singleton (-1))
  rw [fair, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure ((ae_dirac_iff h).2 (Or.inl rfl)) _,
    Measure.ae_smul_measure ((ae_dirac_iff h).2 (Or.inr rfl)) _⟩

/-- Some deterministic choice of signs makes `∑ ± zⁿ / √(n (⌊log₂ n⌋ + 1))` converge at a point of
the unit circle. -/
example : ∃ e : ℕ → ℝ, (∀ n, e n = 1 ∨ e n = -1) ∧ ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ L : ℂ, Tendsto
    (fun N : ℕ => ∑ n ∈ Finset.range N, ((e n * coeff n : ℝ) : ℂ) * z ^ n) atTop (𝓝 L) := by
  let instLocalAuto1 : MeasureSpace (ℕ → ℝ) := ⟨Measure.infinitePi fun _ => fair⟩
  have : IsProbabilityMeasure (volume : Measure (ℕ → ℝ)) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => fair))
  have hlaw : ∀ n, MeasurePreserving (fun ω : ℕ → ℝ => ω n) volume fair := fun n =>
    ⟨measurable_pi_apply n, Measure.infinitePi_map_eval (fun _ : ℕ => fair) n⟩
  have hval : ∀ n, ∀ᵐ ω : ℕ → ℝ, ω n = 1 ∨ ω n = -1 := fun n =>
    (hlaw n).quasiMeasurePreserving.ae ae_fair
  have h : IsRandomSignSequence fun (n : ℕ) (ω : ℕ → ℝ) => ω n := by
    refine ⟨fun n => measurable_pi_apply n, ?_, hval, fun n => ?_⟩
    · exact iIndepFun_infinitePi (P := fun _ : ℕ => fair) (X := fun _ => id)
        fun _ => measurable_id
    · exact ((hlaw n).measure_preimage (measurableSet_singleton 1).nullMeasurableSet).trans fair_one
  obtain ⟨e, he, hz⟩ := ((ae_all_iff.2 hval).and (randomSeriesHasConvergentPoint_holds coeff
    not_summable_coeff_sq coeff_isLittleO (ℕ → ℝ) _ h)).exists
  exact ⟨e, he, hz⟩

end MathlibExtTest.Probability.RandomPowerSeriesConvergentPointErdosProblem527
