/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.WeakDependence
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Tests for strong mixing and Phillips's weak-dependence conditions

The strong mixing measure is nonnegative under a probability measure, and it vanishes when the
second σ-field is trivial. A constant sequence has all strong mixing coefficients equal to zero,
so it is strong mixing. The zero sequence of random vectors in $\mathbb R^1$ does not satisfy
Phillips's Assumption 1, since its long-run covariance matrix is zero, while for vectors in
$\mathbb R^0$ every sequence satisfies it.
-/

namespace MathlibExtTest.Probability.WeakDependence

open MeasureTheory Filter Topology MathlibExt.Probability.WeakDependence

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

-- Every term of the supremum is at most `1` under a probability measure.
private theorem term_le_one (P : Measure[m0] Ω) [IsProbabilityMeasure P] (A B : Set Ω) :
    |P.real (A ∩ B) - P.real A * P.real B| ≤ 1 := by
  have h₁ : P.real (A ∩ B) ≤ 1 := measureReal_le_one
  have h₂ : P.real A ≤ 1 := measureReal_le_one
  have h₃ : P.real B ≤ 1 := measureReal_le_one
  have h₄ : 0 ≤ P.real (A ∩ B) := measureReal_nonneg
  have h₅ : 0 ≤ P.real A := measureReal_nonneg
  have h₆ : 0 ≤ P.real B := measureReal_nonneg
  have h₇ : P.real A * P.real B ≤ 1 := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith

-- The strong mixing measure is nonnegative under a probability measure.
example (P : Measure[m0] Ω) [IsProbabilityMeasure P] (𝒜 ℬ : MeasurableSpace Ω) :
    0 ≤ strongMixingMeasure P 𝒜 ℬ := by
  rw [strongMixingMeasure_eq]
  refine le_csSup ⟨1, ?_⟩ ⟨∅, ∅, @MeasurableSet.empty Ω 𝒜, @MeasurableSet.empty Ω ℬ, by simp⟩
  rintro x ⟨A, B, -, -, rfl⟩
  exact term_le_one P A B

-- The strong mixing measure vanishes against the trivial σ-field.
theorem strongMixingMeasure_bot (P : Measure[m0] Ω) [IsProbabilityMeasure P]
    (𝒜 : MeasurableSpace Ω) : strongMixingMeasure P 𝒜 ⊥ = 0 := by
  rw [strongMixingMeasure_eq]
  have : {x | ∃ A B : Set Ω, MeasurableSet[𝒜] A ∧ MeasurableSet[(⊥ : MeasurableSpace Ω)] B ∧
      x = |P.real (A ∩ B) - P.real A * P.real B|} = {0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨A, B, -, hB, rfl⟩
      rcases MeasurableSpace.measurableSet_bot_iff.1 hB with rfl | rfl
      · simp
      · simp
    · rintro rfl
      exact ⟨∅, ∅, @MeasurableSet.empty Ω 𝒜, @MeasurableSet.empty Ω ⊥, by simp⟩
  rw [this, csSup_singleton]

-- A constant sequence generates only the trivial σ-field, so all its coefficients vanish.
theorem strongMixingCoeff_const {β : Type*} [MeasurableSpace β] (P : Measure[m0] Ω)
    [IsProbabilityMeasure P] (b : β) (m : ℕ) :
    strongMixingCoeff P (fun _ _ => b) m = 0 := by
  rw [strongMixingCoeff_eq]
  simp only [MeasurableSpace.comap_const, iSup_bot, strongMixingMeasure_bot]
  have : {a : ℝ | ∃ j : ℕ, 1 ≤ j ∧ a = 0} = {0} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨1, le_rfl, h⟩⟩
  rw [this, csSup_singleton]

-- A constant sequence is strong mixing.
example {β : Type*} [MeasurableSpace β] (P : Measure[m0] Ω) [IsProbabilityMeasure P] (b : β) :
    IsStrongMixing P (fun _ _ => b) := by
  rw [isStrongMixing_iff, funext (strongMixingCoeff_const P b)]
  exact tendsto_const_nhds

-- The zero sequence in `ℝ¹` fails Phillips's Assumption 1: its long-run covariance is zero.
example (P : Measure[m0] Ω) [IsProbabilityMeasure P] :
    ¬ SatisfiesPhillipsAssumption P (fun _ _ => (0 : Fin 1 → ℝ)) := by
  rw [satisfiesPhillipsAssumption_iff]
  rintro ⟨β, ε, -, -, -, -, ⟨V, hT, hV⟩, -⟩
  have h0 : (fun T : ℕ => (T : ℝ)⁻¹ • Matrix.of fun i k =>
      ∫ ω, partialSum (fun _ _ => (0 : Fin 1 → ℝ)) T ω i *
        partialSum (fun _ _ => (0 : Fin 1 → ℝ)) T ω k ∂P) = fun _ => 0 := by
    funext T
    ext i k
    simp [partialSum_eq]
  rw [h0] at hT
  obtain rfl : V = 0 := tendsto_nhds_unique hT tendsto_const_nhds
  exact lt_irrefl _ (hV.diag_pos (i := 0))

-- For vectors in `ℝ⁰` every sequence satisfies Phillips's Assumption 1.
example (P : Measure[m0] Ω) [IsProbabilityMeasure P] (ξ : ℕ → Ω → Fin 0 → ℝ) :
    SatisfiesPhillipsAssumption P ξ := by
  have hξ : ξ = fun _ _ => (0 : Fin 0 → ℝ) := by
    funext t ω i
    exact i.elim0
  have hcoeff : ∀ m, strongMixingCoeff P ξ m = 0 := fun m => by
    rw [hξ]
    exact strongMixingCoeff_const P 0 m
  rw [satisfiesPhillipsAssumption_iff]
  refine ⟨3, 1, by norm_num, one_pos, fun t _ => ?_, ?_, ⟨0, ?_, ?_⟩, ?_, ?_⟩
  · rw [hξ]
    exact ⟨integrable_zero _ _ _, by simp⟩
  · simp
  · exact tendsto_const_nhds.congr fun T => Subsingleton.elim _ _
  · refine ⟨by ext i; exact i.elim0, fun x hx => (hx (Subsingleton.elim x 0)).elim⟩
  · rw [isStrongMixing_iff, funext hcoeff]
    exact tendsto_const_nhds
  · simp only [hcoeff]
    rw [Real.zero_rpow (by norm_num)]
    exact summable_zero

end MathlibExtTest.Probability.WeakDependence
