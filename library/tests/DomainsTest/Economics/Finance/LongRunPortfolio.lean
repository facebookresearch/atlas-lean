/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Finance.LongRunPortfolio

/-!
# Tests for the long-run portfolio model

The conjugate exponent of `p = 1/2` is `-1`; `p = 0` is not a power utility exponent, so no pair
is long-run optimal for it; the drift of `(R, Y)` restricts to `μ` and `b`; a constant function is
of class `C^{2,γ}`; constant coefficients with identity volatilities satisfy Assumption 1; the
jointGenerator vanishes on constants; with a zero rate the safe asset keeps its
price; and the moment of the constant `1` under a probability measure is `1`.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace Domains.Economics.Finance.LongRunPortfolio

variable {n k : ℕ}

example : conjugateExponent (1 / 2) = -1 := by
  norm_num [conjugateExponent, Real.conjExponent]

example : IsPowerUtilityExponent (1 / 2) := by
  norm_num [IsPowerUtilityExponent]

example (c : MarketCoefficients n k) (E : Set (Fin k → ℝ)) (π : (Fin k → ℝ) → Fin n → ℝ)
    (η : (Fin k → ℝ) → Fin k → ℝ) : ¬ IsLongRunOptimal c E 0 π η :=
  fun h ↦ h.1.2 rfl

example (c : MarketCoefficients n k) (y : Fin k → ℝ) (i : Fin n) (j : Fin k) :
    jointDrift c y (Sum.inl i) = c.μ y i ∧ jointDrift c y (Sum.inr j) = c.b y j :=
  ⟨rfl, rfl⟩

example (E : Set (Fin k → ℝ)) (γ : ℝ≥0) (v : ℝ) :
    IsLocallyHolderContDiffOn 2 γ (fun _ : Fin k → ℝ ↦ v) E := by
  refine ⟨contDiffOn_const, fun K _ _ ↦ ⟨0, ?_⟩⟩
  rw [iteratedFDeriv_const_of_ne (n := 2) (by norm_num) v]
  exact (HolderWith.const (C := 0)).holderOnWith K

/-- A constant function is of class `C^{m,γ}` on every set. -/
private theorem isLocallyHolderContDiffOn_const {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (m : ℕ) (γ : ℝ≥0) (v : F) (E : Set (Fin k → ℝ)) :
    IsLocallyHolderContDiffOn m γ (fun _ : Fin k → ℝ ↦ v) E := by
  refine ⟨contDiffOn_const, fun K _ _ ↦ ⟨0, ?_⟩⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [iteratedFDeriv_zero_eq_comp]
    exact (HolderWith.const (C := 0)).holderOnWith K
  · rw [iteratedFDeriv_const_of_ne hm.ne' v]
    exact (HolderWith.const (C := 0)).holderOnWith K

/-- Constant coefficients with identity volatilities and zero correlation: constant investment
opportunities. -/
private def constCoefficients (r : ℝ) (μ : Fin n → ℝ) (b : Fin k → ℝ) : MarketCoefficients n k :=
  ⟨fun _ ↦ r, fun _ ↦ μ, fun _ ↦ b, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0⟩

/-- Constant coefficients with identity volatilities satisfy Assumption 1 on every set. -/
example (E : Set (Fin k → ℝ)) (γ : ℝ≥0) (r : ℝ) (μ : Fin n → ℝ) (b : Fin k → ℝ) :
    IsRegularMarket (constCoefficients r μ b) E γ := by
  refine ⟨isLocallyHolderContDiffOn_const 0 γ r E, isLocallyHolderContDiffOn_const 1 γ b E,
    isLocallyHolderContDiffOn_const 1 γ μ E,
    isLocallyHolderContDiffOn_const 2 γ (fun i j ↦ stateCov (constCoefficients r μ b) 0 i j) E,
    isLocallyHolderContDiffOn_const 2 γ (fun i j ↦ excessCov (constCoefficients r μ b) 0 i j) E,
    isLocallyHolderContDiffOn_const 2 γ
      (fun i j ↦ returnStateCov (constCoefficients r μ b) 0 i j) E,
    fun _ _ ↦ ⟨?_, ?_⟩⟩ <;>
  simpa [constCoefficients, stateCov, excessCov] using Matrix.PosDef.one

example (c : MarketCoefficients n k) (v : ℝ) (x : Fin n ⊕ Fin k → ℝ) :
    jointGenerator c (fun _ ↦ v) x = 0 := by
  simp [jointGenerator, iteratedFDeriv_const_of_ne]

example {Ω : Type*} (c : MarketCoefficients n k) (hr : c.r = fun _ ↦ 0) (Y : ℝ≥0 → Ω → Fin k → ℝ)
    (s₀ : ℝ) (t : ℝ≥0) (ω : Ω) : safePrice c Y s₀ t ω = s₀ := by
  simp [safePrice, hr]

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (s : ℝ) :
    expectedPower P (fun _ ↦ 1) s = 1 := by
  simp [expectedPower]

end Domains.Economics.Finance.LongRunPortfolio
