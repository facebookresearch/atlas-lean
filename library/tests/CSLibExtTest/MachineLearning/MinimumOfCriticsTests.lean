/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.MinimumOfCritics
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The minimum of several critics: tests

* Two critics and three actions, with independent measurable estimates each above the common true
  value with probability `1/2`: the clipped target is above it with probability `37/64`.
* Two critics and two actions under the same assumptions: at most `1/2`.
* Two independent fair coins with values `±1`: the expected minimum is `-1/2`.
-/

public section

namespace CSLibExtTest.MachineLearning.MinimumOfCriticsTests

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.MinimumOfCritics

variable {Ω : Type*} [MeasurableSpace Ω]

-- Two critics, three actions, independent measurable estimates, common exceedance probability
-- `1/2`: `37/64`.
example {P : Measure Ω} (Q : Fin 2 → Fin 3 → Ω → ℝ) (hQ : ∀ k a, Measurable (Q k a))
    (hind : iIndepFun (fun ka : Fin 2 × Fin 3 ↦ Q ka.1 ka.2) P) (q : ℝ)
    (hp : ∀ k a, P.real {ω | q < Q k a ω} = 1 / 2) :
    P.real {ω | q < ⨆ a, ⨅ k, Q k a ω} = 37 / 64 := by
  rw [(measureReal_max_min_gt Q hQ hind q (1 / 2) hp).1]
  simp only [Fintype.card_fin]
  norm_num

-- Two critics, two actions, independent measurable estimates, common exceedance probability `1/2`:
-- at most `1/2`.
example {P : Measure Ω} (Q : Fin 2 → Fin 2 → Ω → ℝ) (hQ : ∀ k a, Measurable (Q k a))
    (hind : iIndepFun (fun ka : Fin 2 × Fin 2 ↦ Q ka.1 ka.2) P) (q : ℝ)
    (hp : ∀ k a, P.real {ω | q < Q k a ω} = 1 / 2) :
    P.real {ω | q < ⨆ a, ⨅ k, Q k a ω} ≤ 1 / 2 :=
  (measureReal_max_min_gt Q hQ hind q (1 / 2) hp).2.2.2 rfl (by simp)

/-- Two fair coins, uniform on `Bool × Bool`. -/
private noncomputable abbrev coins : Measure (Bool × Bool) :=
  (PMF.ofFintype (fun _ ↦ 4⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
    norm_num
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))).toMeasure

/-- A coin with values `±1`. -/
private def sign (b : Bool) : ℝ := if b then 1 else -1

-- Integrals against the two coins are averages over the four outcomes.
private theorem integral_coins (f : Bool × Bool → ℝ) :
    ∫ ω, f ω ∂coins =
      (f (true, true) + f (true, false) + f (false, true) + f (false, false)) / 4 := by
  rw [integral_fintype Integrable.of_finite]
  have h : ∀ x : Bool × Bool, coins.real {x} = 1 / 4 := fun x ↦ by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      PMF.ofFintype_apply]
    norm_num
  simp only [h, smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

-- Two independent fair coins with values `±1`: the expected minimum is `-1/2`.
example : ∫ ω, min (sign ω.1) (sign ω.2) ∂coins = -1 / 2 := by
  have hX : ∫ ω, sign ω.1 ∂coins = ∫ ω, sign ω.2 ∂coins := by
    rw [integral_coins, integral_coins]
    simp only [sign]
    norm_num
  have h := (integral_min_eq (P := coins) (X := fun ω ↦ sign ω.1) (Y := fun ω ↦ sign ω.2)
    Integrable.of_finite Integrable.of_finite hX).1
  rw [h, integral_coins, integral_coins]
  simp only [sign]
  norm_num

end CSLibExtTest.MachineLearning.MinimumOfCriticsTests
