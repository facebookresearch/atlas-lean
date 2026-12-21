/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PhenotypeStructuredTumourImmune
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Tests for the phenotype-structured tumour–immune model: the standing hypotheses on a
constant-coefficient model and their failure for a vanishing proliferation rate; mass, pressure,
stimulation and fitness values; strict maximizers on `[0, 1]`; the a priori bounds; the limit
mass and lymphocyte profiles of a Dirac limit; a steady state that is a classical solution and
a constant profile that is not; weak convergence of constant densities to the uniform law and
its failure for the zero measure and a Dirac mass outside `[0, 1]`; the unique-fittest
assumptions for an increasing proliferation rate and their failure for constant coefficients,
the last also derived from the innate concentration theorem. -/

@[expose] public section

open Domains.Biology.CancerGenomics.PhenotypeStructuredTumourImmune
open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace DomainsTest.Biology.CancerGenomics.PhenotypeStructuredTumourImmune

/-- A constant-coefficient model: `r = 2`, `d = μ = ν = ω = k₁ = k₂ = 1`, `Ψ = 2`. -/
noncomputable def M₀ : Model where
  r := fun _ => 2
  d := fun _ => 1
  μ := fun _ => 1
  Ψ := fun _ _ => 2
  ν := fun _ => 1
  ω := fun _ _ => 1
  k₁ := 1
  k₂ := 1

/-- The model `M₀` with the increasing proliferation rate `r(x) = 1 + x`. -/
noncomputable def M₁ : Model := { M₀ with r := fun x => 1 + x }

/-- The model `M₀` with the non-constant kernels `Ψ(x, y) = 1 + y` and `ω(x, y) = 1 + x`. -/
noncomputable def M₂ : Model := { M₀ with Ψ := fun _ y => 1 + y, ω := fun x _ => 1 + x }

/-! ### Standing hypotheses -/

theorem hypotheses_M₀ : M₀.Hypotheses where
  continuousOn_r := continuousOn_const
  continuousOn_d := continuousOn_const
  continuousOn_μ := continuousOn_const
  continuousOn_ν := continuousOn_const
  continuousOn_Ψ := continuousOn_const
  continuousOn_ω := continuousOn_const
  r_pos := fun _ _ => by norm_num [M₀]
  d_pos := fun _ _ => by norm_num [M₀]
  μ_pos := fun _ _ => by norm_num [M₀]
  ν_pos := fun _ _ => by norm_num [M₀]
  Ψ_pos := fun _ _ _ _ => by norm_num [M₀]
  ω_pos := fun _ _ _ _ => by norm_num [M₀]
  k₁_pos := by norm_num [M₀]
  k₂_pos := by norm_num [M₀]

example : M₁.Hypotheses where
  continuousOn_r := (continuous_const.add continuous_id).continuousOn
  continuousOn_d := continuousOn_const
  continuousOn_μ := continuousOn_const
  continuousOn_ν := continuousOn_const
  continuousOn_Ψ := continuousOn_const
  continuousOn_ω := continuousOn_const
  r_pos := fun x hx => by simp only [M₁]; linarith [hx.1]
  d_pos := fun _ _ => by norm_num [M₁, M₀]
  μ_pos := fun _ _ => by norm_num [M₁, M₀]
  ν_pos := fun _ _ => by norm_num [M₁, M₀]
  Ψ_pos := fun _ _ _ _ => by norm_num [M₁, M₀]
  ω_pos := fun _ _ _ _ => by norm_num [M₁, M₀]
  k₁_pos := by norm_num [M₁, M₀]
  k₂_pos := by norm_num [M₁, M₀]

example : ¬ ({ M₀ with r := fun _ => 0 } : Model).Hypotheses := fun h => by
  have := h.r_pos 0 ⟨le_rfl, zero_le_one⟩
  norm_num at this

/-! ### Mass, pressure, stimulation and fitness -/

example : mass (fun _ => 3) = 3 := by simp [mass]

example : mass (fun x => x) = 1 / 2 := by norm_num [mass, integral_id]

example : mass (fun x => x) ≠ 1 := by norm_num [mass, integral_id]

example (x : ℝ) : pressure M₀ (fun _ => 1 / 2) x = 1 := by norm_num [pressure, M₀]

example (x : ℝ) : pressure M₀ (fun _ => 1) x ≠ 1 := by norm_num [pressure, M₀]

example (y : ℝ) : stimulation M₀ (fun x => x) y = 1 / 2 := by
  norm_num [stimulation, M₀, integral_id]

example (x : ℝ) : fitness M₀ 1 1 x = 0 := by norm_num [fitness, M₀]

example : fitness M₁ 1 0 (1 / 2) = 1 / 2 := by norm_num [fitness, M₁, M₀]

example : fitness M₁ 1 0 0 ≠ fitness M₁ 1 0 1 := by norm_num [fitness, M₁, M₀]

/-! ### Strict maximizers -/

example : IsStrictArgmax (fun x => -(x - 1 / 2) ^ 2) (1 / 2) := by
  refine ⟨⟨by norm_num, by norm_num⟩, fun x _ hx => ?_⟩
  have h := lt_of_le_of_ne (sq_nonneg (x - 1 / 2))
    (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hx)))
  simp only [sub_self]
  linarith

example : ¬ IsStrictArgmax (fun x => -(x - 1 / 2) ^ 2) 0 := fun h => by
  have := h.2 (1 / 2) ⟨by norm_num, by norm_num⟩ (by norm_num)
  norm_num at this

example : ¬ IsStrictArgmax (fun _ : ℝ => (0 : ℝ)) 0 := fun h => by
  have := h.2 1 ⟨zero_le_one, le_rfl⟩ one_ne_zero
  exact lt_irrefl _ this

example : ¬ IsStrictArgmax (fun x : ℝ => x) 2 := fun h => by
  have := h.1.2
  norm_num at this

/-! ### A priori bounds -/

theorem carryingCapacity_M₀ : carryingCapacity M₀ = 2 := by
  have : (fun x => M₀.r x / M₀.d x) '' Icc (0 : ℝ) 1 = {2} := by
    change (fun _ => (2 : ℝ) / 1) '' Icc (0 : ℝ) 1 = {2}
    rw [(nonempty_Icc.2 zero_le_one).image_const]
    norm_num
  rw [carryingCapacity, this, csSup_singleton]

theorem carryingCapacity_M₁ : carryingCapacity M₁ = 2 := by
  refine IsGreatest.csSup_eq ⟨⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num [M₁, M₀]⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simp only [M₁, M₀, div_one]
  linarith [hx.2]

example : carryingCapacity M₁ ≠ 1 := by rw [carryingCapacity_M₁]; norm_num

theorem stimulationMax_M₀ (y : ℝ) : stimulationMax M₀ y = 1 := by
  have : (fun x => M₀.ω x y) '' Icc (0 : ℝ) 1 = {1} := by
    change (fun _ => (1 : ℝ)) '' Icc (0 : ℝ) 1 = {1}
    rw [(nonempty_Icc.2 zero_le_one).image_const]
  rw [stimulationMax, this, csSup_singleton]

theorem effectorBound_M₀ (y : ℝ) : effectorBound M₀ y = 2 := by
  rw [effectorBound, stimulationMax_M₀, carryingCapacity_M₀]
  norm_num [M₀]

theorem pressureBound_M₀ : pressureBound M₀ (fun _ => 2) = 4 := by
  simp only [pressureBound, effectorBound_M₀]
  norm_num

example : pressureBound M₀ (fun _ => 1) ≠ 4 := by
  simp only [pressureBound, effectorBound_M₀]
  norm_num

/-! ### Limit profiles of a Dirac limit -/

example : limitMass ((2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) = 2 := by
  simp [limitMass, measureReal_def]

example (y : ℝ) : naiveLimit M₀ ((2 : ℝ≥0∞) • Measure.dirac (1 / 2 : ℝ)) y = 2 := by
  simp [naiveLimit, M₀, measureReal_def]

example (y : ℝ) :
    effectorLimit M₀ ((2 : ℝ≥0∞) • Measure.dirac (1 / 2 : ℝ)) y = 2 / 3 := by
  simp [effectorLimit, naiveLimit, limitMass, M₀, measureReal_def]
  norm_num

example (y : ℝ) : effectorLimit M₀ 0 y = 0 := by
  simp [effectorLimit, naiveLimit]

/-! ### Classical solutions -/

/-- The steady state `n = 1`, `ℓ = 1/2`, `p = 1` of `M₀`. -/
theorem isSolution_steady :
    IsSolution M₀ (fun _ _ => 1) (fun _ _ => 1 / 2) (fun _ _ => 1) where
  continuousOn_n := continuousOn_const
  continuousOn_ℓ := continuousOn_const
  continuousOn_p := continuousOn_const
  hasDerivAt_n := fun t _ x _ =>
    (hasDerivAt_const t (1 : ℝ)).congr_deriv (by norm_num [mass, pressure, M₀])
  hasDerivAt_ℓ := fun t _ y _ =>
    (hasDerivAt_const t (1 / 2 : ℝ)).congr_deriv (by norm_num [mass, M₀])
  hasDerivAt_p := fun t _ y _ =>
    (hasDerivAt_const t (1 : ℝ)).congr_deriv (by norm_num [stimulation, M₀])

example : ¬ IsSolution M₀ (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0) := by
  intro h
  have h1 := h.hasDerivAt_n 1 one_pos 0 ⟨le_rfl, zero_le_one⟩
  have h2 := h1.unique (hasDerivAt_const (1 : ℝ) (1 : ℝ))
  norm_num [mass, pressure, M₀] at h2

/-! ### Weak convergence -/

theorem tendstoWeakly_const :
    TendstoWeakly (fun _ _ => 1) (volume.restrict (Icc (0 : ℝ) 1)) where
  isFiniteMeasure := inferInstance
  measure_compl := by
    rw [Measure.restrict_apply' measurableSet_Icc]
    simp
  tendsto := fun g _ => by
    simp only [mul_one]
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
    exact tendsto_const_nhds

example : ¬ TendstoWeakly (fun _ _ => 1) 0 := fun h => by
  have := h.tendsto (fun _ => 1) continuous_const
  simp at this

example : ¬ TendstoWeakly (fun _ _ => 1) (Measure.dirac (2 : ℝ)) := fun h => by
  have := h.measure_compl
  rw [Measure.dirac_apply' _ measurableSet_Icc.compl] at this
  simp [Set.indicator, show (2 : ℝ) ∉ Icc 0 1 by norm_num] at this

/-! ### Unique fittest traits -/

example : HasUniqueFittestTrait M₁ (fun _ => 2) := by
  intro ρ φ _ _ _ _
  refine ⟨1, ⟨zero_le_one, le_rfl⟩, fun x hx hne => ?_⟩
  have : x < 1 := lt_of_le_of_ne hx.2 hne
  simp only [fitness, M₁, M₀]
  linarith

example : ¬ HasUniqueFittestTrait M₀ (fun _ => 2) := by
  intro h
  obtain ⟨x₀, -, hmax⟩ := h 1 1 one_pos (by rw [carryingCapacity_M₀]; norm_num) one_pos
    (by rw [pressureBound_M₀]; norm_num)
  by_cases hx : x₀ = 0
  · have := hmax 1 ⟨zero_le_one, le_rfl⟩ (by rw [hx]; norm_num)
    simp [fitness, M₀] at this
  · have := hmax 0 ⟨le_rfl, zero_le_one⟩ (Ne.symm hx)
    simp [fitness, M₀] at this

example : HasUniqueFittestTraitAdaptive M₁ := by
  intro ρ _ _ ℓ _ _
  refine ⟨1, ⟨zero_le_one, le_rfl⟩, fun x hx hne => ?_⟩
  have : x < 1 := lt_of_le_of_ne hx.2 hne
  simp only [fitness, pressure, M₁, M₀]
  linarith

example : ¬ HasUniqueFittestTraitAdaptive M₀ := by
  intro h
  obtain ⟨x₀, -, hmax⟩ := h 1 one_pos (by rw [carryingCapacity_M₀]; norm_num) (fun _ => 1)
    continuousOn_const (fun y _ => ⟨zero_le_one, by rw [effectorBound_M₀]; norm_num⟩)
  by_cases hx : x₀ = 0
  · have := hmax 1 ⟨zero_le_one, le_rfl⟩ (by rw [hx]; norm_num)
    simp [fitness, pressure, M₀] at this
  · have := hmax 0 ⟨le_rfl, zero_le_one⟩ (Ne.symm hx)
    simp [fitness, pressure, M₀] at this

/-- The steady state of `M₀` converges weakly to the uniform law, which is no Dirac mass, so by
the innate concentration theorem `M₀` has no unique fittest trait. -/
example : ¬ HasUniqueFittestTrait M₀ (fun _ => 2) := by
  intro hfit
  obtain ⟨-, -, x₀, hx, -⟩ := innate_concentration hypotheses_M₀ (fun _ _ => rfl) hfit
    isSolution_steady (fun _ _ => one_pos) (fun _ _ => by norm_num) (fun _ _ => one_pos)
    tendstoWeakly_const
  have h0 : volume.restrict (Icc (0 : ℝ) 1) {x₀} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton x₀)]
    exact measure_mono_null inter_subset_left Real.volume_singleton
  have h1 : (volume.restrict (Icc (0 : ℝ) 1) univ • Measure.dirac x₀) {x₀} = 1 := by
    simp [Measure.restrict_apply MeasurableSet.univ, Real.volume_Icc]
  have h2 := congrArg (fun m : Measure ℝ => m {x₀}) hx
  rw [h0, h1] at h2
  exact zero_ne_one h2

/-! ### Argument order of the kernels -/

theorem integral_one_add : ∫ x in (0 : ℝ)..1, (1 + x) = 3 / 2 := by
  rw [intervalIntegral.integral_add intervalIntegrable_const
    intervalIntegral.intervalIntegrable_id]
  norm_num [integral_id]

theorem stimulation_M₂ : stimulation M₂ (fun _ => 1) 0 = 3 / 2 := by
  simp only [stimulation, M₂, mul_one]
  exact integral_one_add

example : stimulation M₂ (fun _ => 1) 0 ≠ 1 := by rw [stimulation_M₂]; norm_num

theorem pressure_M₂ : pressure M₂ (fun _ => 1) 0 = 3 / 2 := by
  simp only [pressure, M₂, mul_one]
  exact integral_one_add

example : pressure M₂ (fun _ => 1) 0 ≠ 1 := by rw [pressure_M₂]; norm_num

theorem stimulationMax_M₂ : stimulationMax M₂ 0 = 2 := by
  rw [stimulationMax]
  refine IsGreatest.csSup_eq ⟨⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num [M₂]⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simp only [M₂]
  linarith [hx.2]

example : stimulationMax M₂ 0 ≠ 1 := by rw [stimulationMax_M₂]; norm_num

theorem naiveLimit_M₂ : naiveLimit M₂ ((2 : ℝ≥0∞) • Measure.dirac (1 / 2 : ℝ)) 0 = 3 := by
  norm_num [naiveLimit, M₂, M₀]

example : naiveLimit M₂ ((2 : ℝ≥0∞) • Measure.dirac (1 / 2 : ℝ)) 0 ≠ 2 := by
  rw [naiveLimit_M₂]; norm_num

example : effectorLimit M₂ ((2 : ℝ≥0∞) • Measure.dirac (1 / 2 : ℝ)) 0 = 1 := by
  norm_num [effectorLimit, naiveLimit, limitMass, M₂, M₀, measureReal_def]

theorem carryingCapacity_M₂ : carryingCapacity M₂ = 2 := carryingCapacity_M₀

theorem effectorBound_M₂ : effectorBound M₂ 0 = 4 := by
  rw [effectorBound, stimulationMax_M₂, carryingCapacity_M₂]
  norm_num [M₂, M₀]

example : effectorBound M₂ 0 ≠ 2 := by rw [effectorBound_M₂]; norm_num

end DomainsTest.Biology.CancerGenomics.PhenotypeStructuredTumourImmune
