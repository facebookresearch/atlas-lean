/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
import MathlibExt.Probability.HoeffdingBounded

/-!
# Finite-class holdout bound

For finitely many candidate losses `f j : Z → ℝ`, `j : Fin M`, fixed before sampling, measurable
and almost surely in `[0, 1]`, and an iid validation sample `S : Fin n → Z` from `μ`, every
empirical mean `n⁻¹ ∑ i, f j (S i)` is within `ε` of `∫ z, f j z ∂μ` except on a set of
probability at most `2 M exp (-2 n ε ^ 2)`.

The proof applies the two-sided Hoeffding inequality for averages to each candidate, then a
finite union bound. No risk or sample-law definitions are introduced: the empirical and
population means are written out, and the sample law is `Measure.pi`.

## Main results

* `ProbabilityTheory.measure_exists_abs_empirical_sub_integral_ge_le`: the finite-class bound.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- **Finite-class holdout bound.** For `M` fixed measurable losses with values in `[0, 1]` and
`n > 0` iid draws from `μ`, some empirical mean deviates from its population mean by at least
`ε` with probability at most `2 M exp (-2 n ε ^ 2)`. -/
theorem measure_exists_abs_empirical_sub_integral_ge_le
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    {M n : ℕ} (hn : 0 < n) (f : Fin M → Z → ℝ) (hf : ∀ j, Measurable (f j))
    (hbd : ∀ j, ∀ᵐ z ∂μ, f j z ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n => μ).real
        {S : Fin n → Z | ∃ j : Fin M,
          ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f j (S i) - ∫ z, f j z ∂μ|} ≤
      2 * (M : ℝ) * Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  have hU : {S : Fin n → Z | ∃ j : Fin M,
      ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f j (S i) - ∫ z, f j z ∂μ|} =
      ⋃ j : Fin M, {S : Fin n → Z |
        ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f j (S i) - ∫ z, f j z ∂μ|} := by
    ext S
    simp
  rw [hU]
  calc _ ≤ ∑ j : Fin M, (Measure.pi fun _ : Fin n => μ).real {S : Fin n → Z |
          ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f j (S i) - ∫ z, f j z ∂μ|} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin M, 2 * Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hind := iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ => f j)
          (fun _ => (hf j).aemeasurable)
        have h := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le hind
          (fun i => ((hf j).comp (measurable_pi_apply i)).aemeasurable)
          (fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ) i).ae (hbd j)) hε
        have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        simpa only [integral_comp_eval (μ := fun _ : Fin n => μ) (hf j).aestronglyMeasurable,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div,
          inv_mul_cancel_left₀ hn', sub_zero, one_pow, div_one] using h
    _ = 2 * (M : ℝ) * Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end ProbabilityTheory




namespace ProbabilityTheory

open MeasureTheory

/-- Deterministic tie-broken empirical-risk minimizer over the finite candidate class
(registry-required public selector API), directly the `Finite.exists_min` witness. -/
noncomputable def ermIdx {Z : Type*} [MeasurableSpace Z] {M n : ℕ} [NeZero M]
    (f : Fin M → Z → ℝ) (S : Fin n → Z) : Fin M := by
  have hne : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp (NeZero.pos M)
  exact Classical.choose (Finite.exists_min (fun j => (n : ℝ)⁻¹ * ∑ i, f j (S i)))

/-- The empirical minimizer attains the least empirical risk (public selector spec). -/
theorem ermIdx_spec {Z : Type*} [MeasurableSpace Z] {M n : ℕ} [NeZero M]
    (f : Fin M → Z → ℝ) (S : Fin n → Z) (j : Fin M) :
    (n : ℝ)⁻¹ * ∑ i, f (ermIdx f S) (S i) ≤ (n : ℝ)⁻¹ * ∑ i, f j (S i) := by
  have hne : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp (NeZero.pos M)
  have h := Classical.choose_spec
    (Finite.exists_min (fun k => (n : ℝ)⁻¹ * ∑ i, f k (S i)))
  exact h j

/-- **Finite validation-ERM corollary.** Outside the bad set of
`measure_exists_abs_empirical_sub_integral_ge_le`, the empirical minimizer's population risk is
at most the best candidate's population risk plus `2ε`. -/
theorem erm_populationRisk_le_best_plus_two
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    {M n : ℕ} [NeZero M] (f : Fin M → Z → ℝ)
    (S : Fin n → Z)
    {ε : ℝ}
    (hS : S ∉ {S | ∃ j : Fin M,
      ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f j (S i) - ∫ z, f j z ∂μ|}) :
    ∫ z, f (ermIdx f S) z ∂μ ≤ (⨅ j, ∫ z, f j z ∂μ) + 2 * ε := by
  have hposM : 0 < M := NeZero.pos M
  have hneM : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hposM
  simp only [Set.mem_ofPred_eq, not_exists, not_le] at hS
  have h_pop_le : ∀ j : Fin M,
      ∫ z, f j z ∂μ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f j (S i) + ε := by
    intro j
    have hj := hS j
    rw [abs_lt] at hj
    obtain ⟨h1, _⟩ := hj
    linarith
  have h_emp_le : ∀ j : Fin M,
      (n : ℝ)⁻¹ * ∑ i : Fin n, f j (S i) ≤ ∫ z, f j z ∂μ + ε := by
    intro j
    have hj := hS j
    rw [abs_lt] at hj
    obtain ⟨_, h2⟩ := hj
    linarith
  have hchain : ∀ j : Fin M,
      ∫ z, f (ermIdx f S) z ∂μ ≤ ∫ z, f j z ∂μ + 2 * ε := by
    intro j
    have h1 := h_pop_le (ermIdx f S)
    have h2 := ermIdx_spec f S j
    have h3 := h_emp_le j
    linarith
  have hle : ∀ j : Fin M,
      ∫ z, f (ermIdx f S) z ∂μ - 2 * ε ≤ ∫ z, f j z ∂μ := by
    intro j
    have hj := hchain j
    linarith
  have hinf : ∫ z, f (ermIdx f S) z ∂μ - 2 * ε ≤ ⨅ j, ∫ z, f j z ∂μ :=
    @le_ciInf _ _ inferInstance hneM _ _ hle
  linarith

end ProbabilityTheory
