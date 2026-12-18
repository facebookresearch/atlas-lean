/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MultipleTesting.Sidak
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Tests for `MathlibExt.Probability.Statistics.MultipleTesting.Sidak`

* Values of Šidák's correction: `1 - (1 - 1/2)^2 = 3/4`, and one test leaves a p-value unchanged.
* The identities behind the derivation from the order-statistic results: the binomial upper tail
  `binomTail 2 1 (1/2)` is `3/4`, and the first order statistic of `(3, 1, 2)` is `1`.
* A non-vacuity witness: the three coordinates of the product of three uniform laws on `[0, 1]`
  are independent uniform p-values, so the hypotheses of the two theorems hold; their minimum is
  at most `1/2` with probability `7/8`, and Šidák's correction of the minimum is uniform. -/

@[expose] public section

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics.MultipleTesting
open MathlibExt.Probability.Statistics.Measurement

namespace MathlibExtTest.Probability.Statistics.MultipleTesting.Sidak

example : sidakCorrection 2 (1 / 2) = 3 / 4 := by
  norm_num [sidakCorrection]

example (p : ℝ) : sidakCorrection 1 p = p := by
  simp

example : binomTail 2 1 (1 / 2) = 3 / 4 := by
  rw [← sidakCorrection_eq_binomTail]
  norm_num [sidakCorrection]

example : orderStatistic (![3, 1, 2] : Fin 3 → ℝ) ⟨0, by norm_num⟩ = 1 := by
  rw [orderStatistic_zero_eq_inf']
  refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 1)).trans_eq (by simp)) ?_
  refine Finset.le_inf' _ _ fun i _ => ?_
  fin_cases i <;> norm_num

/-- The uniform law on `[0, 1]` is a probability measure. -/
instance instIsProbabilityMeasureUniformIcc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by simp⟩

/-- The product of three uniform laws on `[0, 1]`. -/
noncomputable abbrev uniformCube : Measure (Fin 3 → ℝ) :=
  Measure.pi fun _ => volume.restrict (Set.Icc (0 : ℝ) 1)

theorem iIndepFun_coordinates :
    iIndepFun (fun i : (Finset.univ : Finset (Fin 3)) => fun ω : Fin 3 → ℝ => ω i)
      uniformCube :=
  (iIndepFun_pi (X := fun _ (x : ℝ) => x) fun _ => measurable_id.aemeasurable).precomp
    Subtype.val_injective

theorem hasLaw_coordinate (i : Fin 3) :
    HasLaw (fun ω : Fin 3 → ℝ => ω i) (volume.restrict (Set.Icc (0 : ℝ) 1)) uniformCube :=
  (measurePreserving_eval (fun _ : Fin 3 => volume.restrict (Set.Icc (0 : ℝ) 1)) i).hasLaw

/-- The minimum of three independent uniform p-values is at most `1/2` with probability
`1 - (1/2)^3 = 7/8`. -/
example :
    uniformCube {ω | Finset.univ.inf' Finset.univ_nonempty (fun i => ω i) ≤ 1 / 2} =
      ENNReal.ofReal (7 / 8) := by
  rw [measure_inf'_le_eq_of_iIndepFun Finset.univ_nonempty iIndepFun_coordinates
    (fun i _ => hasLaw_coordinate i) ⟨by norm_num, by norm_num⟩]
  norm_num

/-- Šidák's correction of the minimum of three independent uniform p-values is uniform. -/
example :
    HasLaw (fun ω : Fin 3 → ℝ =>
        sidakCorrection (Finset.univ : Finset (Fin 3)).card
          (Finset.univ.inf' Finset.univ_nonempty fun i => ω i))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) uniformCube :=
  hasLaw_sidakCorrection_inf'_of_iIndepFun Finset.univ_nonempty iIndepFun_coordinates
    fun i _ => hasLaw_coordinate i

end MathlibExtTest.Probability.Statistics.MultipleTesting.Sidak
