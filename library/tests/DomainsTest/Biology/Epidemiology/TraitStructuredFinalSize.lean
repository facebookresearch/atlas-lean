/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.TraitStructuredFinalSize

/-! # Tests for the trait-structured final size equation -/

open MeasureTheory
open WantedExt.Biology.Epidemiology.TraitStructuredFinalSizeWanted
open WantedExt.Biology.Epidemiology.NextGenerationOperatorWanted

-- A single trait with zero kernel realizes the subcritical hypotheses.
private noncomputable def zeroModel : TraitModel Unit where
  n := 0
  embed := fun _ => 0
  Φ := Measure.dirac ()
  N := 1
  k0 := fun _ _ => 0
  K0 := 0

private lemma zeroModel_admissible : zeroModel.Admissible where
  hembed := by intro x y; cases x; cases y; simp
  hembed_range := by
    change MeasurableSet (Set.range (fun _ : Unit => (0 : EuclideanSpace ℝ (Fin 0))))
    rw [Set.range_const]
    exact measurableSet_singleton _
  hΦ := inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  hN := zero_lt_one
  hk0_nonneg := fun _ _ => le_rfl
  hk0_bdd := ⟨0, by simp [zeroModel]⟩
  hk0_meas := measurable_const
  hK0 := by
    intro φ
    change ((0 : Lp ℝ 1 (Measure.dirac ())) : Unit → ℝ) =ᵐ[Measure.dirac ()]
      fun _ => 1 * ∫ ξ, (0 : ℝ) * φ ξ ∂(Measure.dirac ())
    filter_upwards [Lp.coeFn_zero ℝ 1 (Measure.dirac ())] with x hx
    simp only [zero_mul, integral_zero, mul_zero]
    exact hx

example : zeroModel.IsFinalSizeSolution 0 := by
  refine ⟨measurable_const, fun _ => le_rfl, fun x => ?_⟩
  simp [TraitModel.finalSizeOp, zeroModel]

example {y : Unit → ℝ} (hy : zeroModel.IsFinalSizeSolution y) : y = 0 := by
  apply (trait_structured_final_size zeroModel zeroModel_admissible).2.2.1 _ y hy
  change gelfandRadius (0 : Lp ℝ 1 (Measure.dirac ()) →L[ℝ] Lp ℝ 1 (Measure.dirac ())) < 1
  simp

-- The supercritical conclusion is pointwise, not merely almost everywhere.
example {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω]
    (M : TraitModel Ω) (hM : M.Admissible) (hc : M.HasEquicontinuousKernel)
    (hp : M.HasUniformlyPositiveIterate) (hr : 1 < generationGrowth M.K0) :
    ∃ y, M.IsFinalSizeSolution y ∧ ∀ x, 0 < y x ∧ y x < 1 := by
  obtain ⟨hex, hb⟩ := (trait_structured_final_size M hM).2.2.2.2.2 inferInstance hc hp hr
  obtain ⟨y, hy, _⟩ := hex
  obtain ⟨ε, hε, h⟩ := hb y hy.1 hy.2
  exact ⟨y, hy.1, fun x => ⟨hε.trans_le (h x).1, (h x).2.trans_lt (sub_lt_self _ hε)⟩⟩

-- On the same singleton, the constant unit kernel and mass two give growth two.
private noncomputable def positiveModel : TraitModel Unit :=
  { zeroModel with N := 2, k0 := fun _ _ => 1, K0 := (2 : ℝ) • 1 }

private lemma positiveModel_admissible : positiveModel.Admissible where
  hembed := zeroModel_admissible.hembed
  hembed_range := zeroModel_admissible.hembed_range
  hΦ := zeroModel_admissible.hΦ
  hN := by change (0 : ℝ) < 2; norm_num
  hk0_nonneg := fun _ _ => zero_le_one
  hk0_bdd := ⟨1, by simp [positiveModel]⟩
  hk0_meas := measurable_const
  hK0 := by
    intro φ
    change ((2 : ℝ) • φ : Lp ℝ 1 (Measure.dirac ())) =ᵐ[Measure.dirac ()]
      fun _ => 2 * ∫ ξ, 1 * φ ξ ∂(Measure.dirac ())
    filter_upwards [Lp.coeFn_smul (2 : ℝ) φ] with x hx
    cases x
    simpa only [integral_dirac, one_mul, Pi.smul_apply, smul_eq_mul] using hx

example : ∃! y, positiveModel.IsFinalSizeSolution y ∧ y ≠ 0 := by
  have hc : positiveModel.HasEquicontinuousKernel := by
    intro ε hε
    exact ⟨1, zero_lt_one, fun _ _ _ => by simpa [positiveModel] using hε⟩
  have hiter (n : ℕ) (x ξ : Unit) : positiveModel.iterKernel n x ξ = 1 := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      change (∫ η, 1 * positiveModel.iterKernel n η ξ ∂(Measure.dirac ())) = 1
      simp only [ih, mul_one, integral_dirac]
  have hp : positiveModel.HasUniformlyPositiveIterate :=
    ⟨0, fun n _ => ⟨1, zero_lt_one, fun x ξ => (hiter n x ξ).ge⟩⟩
  have hr : 1 < generationGrowth positiveModel.K0 := by
    let μ := Measure.dirac ()
    have h1 := memLp_const (μ := μ) (p := 1) (1 : ℝ)
    have nontriv : Nontrivial (Lp ℝ 1 μ) := by
      apply nontrivial_of_ne (h1.toLp _) 0
      intro he
      have h := h1.coeFn_toLp.symm.trans (he ▸ Lp.coeFn_zero ℝ 1 μ)
      simp [μ, Filter.EventuallyEq] at h
    change 1 < gelfandRadius ((2 : ℝ) • (1 : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ))
    rw [gelfandRadius_smul, gelfandRadius_one]
    norm_num
  exact ((trait_structured_final_size positiveModel positiveModel_admissible).2.2.2.2.2
    inferInstance hc hp hr).1
