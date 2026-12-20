/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MultipleTesting.GeneralizedMeanMerging
public import MathlibExtTest.Probability.Statistics.MultipleTesting.MergingFunction

@[expose] public section

open MeasureTheory ProbabilityTheory Set MathlibExt.Probability.Statistics.MultipleTesting
open MathlibExtTest.Probability.Statistics.MultipleTesting.MergingFunction (hasLaw_coe)
open scoped unitInterval ENNReal

namespace MathlibExtTest.Probability.Statistics.MultipleTesting.GeneralizedMeanMerging

/-- The power means of orders `∞` and `-∞` of `1 / 2` and `1` are `1` and `1 / 2`. -/
example : powerMean ⊤ ![(⟨1 / 2, by norm_num, by norm_num⟩ : I), 1] = 1 ∧
    powerMean ⊥ ![(⟨1 / 2, by norm_num, by norm_num⟩ : I), 1] = 1 / 2 := by
  rw [powerMean_top, powerMean_bot]
  constructor
  · refine le_antisymm (ciSup_le fun k => (![(⟨1 / 2, by norm_num, by norm_num⟩ : I), 1] k).2.2)
      (le_ciSup_of_le (Finite.bddAbove_range _) 1 (by simp))
  · refine le_antisymm (ciInf_le_of_le (Finite.bddBelow_range _) 0 (by simp)) (le_ciInf fun k => ?_)
    fin_cases k <;> norm_num

/-- The power mean of order `1` of two p-values is their arithmetic mean. -/
theorem powerMean_one_fin_two (p : Fin 2 → I) : powerMean 1 p = ((p 0 : ℝ) + p 1) / 2 := by
  rw [← EReal.coe_one, powerMean_coe one_ne_zero, Fin.sum_univ_two, ENNReal.rpow_one,
    ENNReal.rpow_one, inv_one, ENNReal.rpow_one, Nat.cast_ofNat, ENNReal.toReal_div,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (p 0).2.1, ENNReal.toReal_ofReal (p 1).2.1, ENNReal.toReal_ofNat]

/-- The geometric mean (order `0`) of `1 / 4` and `1` is `1 / 2`. -/
example : powerMean 0 ![(⟨1 / 4, by norm_num, by norm_num⟩ : I), 1] = 1 / 2 := by
  simp only [powerMean_zero, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.Icc.coe_one, mul_one]
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℕ) by norm_num,
    Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]

/-- The harmonic mean (power mean of order `-1`) of `0` and `1` is `0`. -/
example : powerMean ((-1 : ℝ) : EReal) ![(0 : I), 1] = 0 := by
  rw [powerMean_coe (by norm_num), Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Set.Icc.coe_zero, ENNReal.ofReal_zero,
    ENNReal.zero_rpow_of_neg (by norm_num : (-1 : ℝ) < 0), top_add]
  rw [ENNReal.top_div_of_ne_top (by simp), ENNReal.top_rpow_of_neg (by norm_num),
    ENNReal.toReal_zero]

/-- The constant of the power-mean merging functions at the order `1` is `2`. -/
theorem powerMeanFactor_one : powerMeanFactor 1 = 2 := by
  rw [← EReal.coe_one, powerMeanFactor_coe (by norm_num) one_ne_zero]
  norm_num

/-- The constant of the power-mean merging functions at the order `-1` is `0`, and at `0` and
`∞` it is `e` and `1`. -/
example : powerMeanFactor ((-1 : ℝ) : EReal) = 0 ∧ powerMeanFactor 0 = Real.exp 1 ∧
    powerMeanFactor ⊤ = 1 := by
  refine ⟨?_, powerMeanFactor_zero, powerMeanFactor_top⟩
  have h2 : ((-1 : ℝ) : EReal) ≤ -1 := le_of_eq (by simp)
  rw [powerMeanFactor, ite_eq_right (EReal.coe_ne_top _), ite_eq_left h2]

/-- **Twice the arithmetic mean** of two arbitrarily dependent p-variables `P` and `Q` with
values in `[0, 1]`, that is `P + Q`, is a p-variable. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P Q : Ω → I} (hPm : AEMeasurable P μ) (hQm : AEMeasurable Q μ)
    (hP : IsValidPValue μ fun ω => (P ω : ℝ)) (hQ : IsValidPValue μ fun ω => (Q ω : ℝ)) :
    IsValidPValue μ fun ω => (P ω : ℝ) + Q ω := by
  have h := (isMergingFunction_powerMeanFactor_mul_powerMean (r := 1)
    (by simpa using EReal.coe_lt_coe_iff.2 (by norm_num : (-1 : ℝ) < 1))
    (by norm_num)).isValidPValue_comp (P := ![P, Q]) (Fin.forall_fin_two.2 ⟨hPm, hQm⟩)
    (Fin.forall_fin_two.2 ⟨hP, hQ⟩)
  convert h using 2 with ω
  rw [powerMeanFactor_one, powerMean_one_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

section KolmogorovMeans

variable {K : ℕ} (hK : K ≠ 0) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (P : Fin K → Ω → I) (hPm : ∀ k, AEMeasurable (P k) μ)
  (hP : ∀ k, IsValidPValue μ fun ω => (P k ω : ℝ))
include hK hPm hP

/-- **`e` times the geometric mean** of `K ≥ 1` arbitrarily dependent p-variables with values
in `[0, 1]` is a p-variable. -/
example : IsValidPValue μ fun ω => Real.exp 1 * powerMean 0 fun k => P k ω := by
  simpa only [powerMeanFactor_zero] using
    (isMergingFunction_powerMeanFactor_mul_powerMean (r := 0) (by simp) hK).isValidPValue_comp
      hPm hP

/-- Theorem 2 for the identity `φ(u) = u`, every `ε > 0` and `K ≥ 1` arbitrarily dependent
p-variables with values in `[0, 1]`. -/
example {ε : ℝ} (hε : 0 < ε) :
    μ {ω | kolmogorovMean (fun u : ℝ => (u : EReal)) (fun k => P k ω) ≤
      Function.invFunOn (fun u : ℝ => (u : EReal)) (Icc 0 1)
        ((ε⁻¹ * ∫ u in (0)..ε, ((u : ℝ) : EReal).toReal : ℝ) : EReal)} ≤ ENNReal.ofReal ε :=
  measure_kolmogorovMean_le_le continuous_coe_real_ereal.continuousOn
    (Or.inl fun _ _ _ _ h => EReal.coe_lt_coe_iff.2 h)
    ((continuous_id.integrableOn_Icc (μ := volume)).congr_fun
      (fun u _ => (EReal.toReal_coe u).symm) measurableSet_Icc) hK hε hPm hP

end KolmogorovMeans

/-- The arithmetic mean of two p-values, the power mean of order `1` with factor `1`, is not a
merging function. -/
example : ¬IsMergingFunction fun p : Fin 2 → I => powerMean 1 p := by
  -- For `U` uniform on `[0, 1]`, the mean of `U` and `1 - U` is `1 / 2`, so
  -- `ℙ(mean ≤ 1 / 2) = 1 > 1 / 2`.
  intro h
  have hU1 : HasLaw (fun ω : I => ((unitInterval.symm ω : I) : ℝ))
      (volume.restrict (Icc (0 : ℝ) 1)) volume :=
    (unitInterval.measurePreserving_coe.comp unitInterval.measurePreserving_symm).hasLaw
  have hlaw : ∀ k : Fin 2, HasLaw (fun ω => ((![fun ω => ω, unitInterval.symm] k ω : I) : ℝ))
      (volume.restrict (Icc (0 : ℝ) 1)) volume := by
    intro k
    fin_cases k
    · exact hasLaw_coe
    · exact hU1
  have h1 := h.2.2.2 I volume ![fun ω => ω, unitInterval.symm] hlaw (1 / 2)
    ⟨by norm_num, by norm_num⟩
  have huniv : {ω : I | powerMean 1 (fun k => ![fun ω => ω, unitInterval.symm] k ω) ≤ 1 / 2} =
      univ := by
    refine eq_univ_of_forall fun ω => ?_
    simp only [mem_ofPred_eq, powerMean_one_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      unitInterval.coe_symm_eq]
    linarith
  rw [huniv, measure_univ, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h1
  norm_num at h1

end MathlibExtTest.Probability.Statistics.MultipleTesting.GeneralizedMeanMerging
