/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.SeveralReferencePolicies
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for several reference policies

Two models on three answers, with weights `1/2` and `1/2` and one prompt:
`p₁ = (2/5, 27/50, 3/50)` and `p₂ = (2/5, 3/50, 27/50)`. Both accept the first answer, and each
likes one of the two others that the other model nearly rejects.

* The geometric mean has the normalizing constant `Z = 19/25` and the masses
  `(10/19, 9/38, 9/38)`: the shared answer gets more than half of the mass.
* The mixture has the masses `(2/5, 3/10, 3/10)`: the two disputed answers get more than half.
* Every hypothesis of the three theorems is proved for these models.
-/

@[expose] public section

namespace Cslib.MachineLearning.SeveralReferencePoliciesTests

open Finset Real Cslib.MachineLearning.SeveralReferencePolicies
open Cslib.MachineLearning.KLRegularizedReward InformationTheory

-- A law on three answers with the given real masses.
private noncomputable def law (a b c : ℝ) (h0 : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) (h1 : a + b + c = 1) :
    PMF (Fin 3) :=
  PMF.ofFintype (fun y => ENNReal.ofReal (![a, b, c] y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => by
      fin_cases y
      exacts [h0.1, h0.2.1, h0.2.2]]
    simp [Fin.sum_univ_three, h1])

private lemma law_toReal (a b c : ℝ) (h0 : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) (h1 : a + b + c = 1)
    (y : Fin 3) : (law a b c h0 h1 y).toReal = ![a, b, c] y := by
  rw [law, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  fin_cases y
  exacts [h0.1, h0.2.1, h0.2.2]

-- The two models, for the only prompt.
private noncomputable def p : Fin 2 → Unit → PMF (Fin 3) :=
  ![fun _ => law (2 / 5) (27 / 50) (3 / 50) (by norm_num) (by norm_num),
    fun _ => law (2 / 5) (3 / 50) (27 / 50) (by norm_num) (by norm_num)]

-- The weights `1/2` and `1/2`.
private noncomputable def w : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])

private lemma w_toReal (i : Fin 2) : (w i).toReal = 1 / 2 := by
  simp [w, PMF.ofFintype_apply]

private lemma p_pos (i : Fin 2) (y : Fin 3) : p i () y ≠ 0 := by
  intro h
  have := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_zero] at this
  fin_cases i <;> fin_cases y <;>
    simp [p, law_toReal] at this

private lemma geomWeight_eq (y : Fin 3) : geomWeight p w () y = ![2 / 5, 9 / 50, 9 / 50] y := by
  have hsq : log (9 / 50 : ℝ) * 2 = log (27 / 50) + log (3 / 50) := by
    have h := Real.log_pow (9 / 50 : ℝ) 2
    push_cast at h
    rw [← log_mul (by norm_num) (by norm_num), mul_comm, ← h]
    norm_num
  simp only [geomWeight, Fin.sum_univ_two, w_toReal]
  fin_cases y
  · simp [p, law_toReal]
    rw [show (2 : ℝ)⁻¹ * log (2 / 5) + 2⁻¹ * log (2 / 5) = log (2 / 5) by ring,
      exp_log (by norm_num)]
  · simp [p, law_toReal]
    rw [show (2 : ℝ)⁻¹ * log (27 / 50) + 2⁻¹ * log (3 / 50) = log (9 / 50) by linarith,
      exp_log (by norm_num)]
  · simp [p, law_toReal]
    rw [show (2 : ℝ)⁻¹ * log (3 / 50) + 2⁻¹ * log (27 / 50) = log (9 / 50) by linarith,
      exp_log (by norm_num)]

private lemma geomNormalizer_eq : geomNormalizer p w () = 19 / 25 := by
  simp only [geomNormalizer, Fin.sum_univ_three, geomWeight_eq]
  norm_num

/-! ### The geometric mean and the mixture -/

-- The geometric mean gives more than half of its mass to the shared answer.
example (y : Fin 3) : (geomMean p w () y).toReal = ![10 / 19, 9 / 38, 9 / 38] y := by
  rw [geomMean, PMF.ofFintype_apply, geomNormalizer_eq, geomWeight_eq,
    ENNReal.toReal_ofReal (by fin_cases y <;> norm_num)]
  fin_cases y <;> norm_num

-- The mixture gives more than half of its mass to the two disputed answers.
example (y : Fin 3) : (mixture p w () y).toReal = ![2 / 5, 3 / 10, 3 / 10] y := by
  rw [mixture, PMF.bind_apply, tsum_fintype, Fin.sum_univ_two,
    ENNReal.toReal_add (ENNReal.mul_ne_top (w.apply_ne_top 0) ((p 0 ()).apply_ne_top y))
      (ENNReal.mul_ne_top (w.apply_ne_top 1) ((p 1 ()).apply_ne_top y)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, w_toReal, w_toReal]
  fin_cases y <;> simp [p, law_toReal] <;> norm_num

/-! ### The theorems for these models -/

-- The two models differ, so the normalizing constant is below `1`.
example : geomNormalizer p w () ≠ 1 := by
  intro h
  have hne : p 0 () ≠ p 1 () := by
    intro he
    have := congrArg (fun q : PMF (Fin 3) => (q 1).toReal) he
    simp [p, law_toReal] at this
  have hw : w 0 ≠ 0 ∧ w 1 ≠ 0 := by simp [w, PMF.ofFintype_apply]
  exact hne (((geomMean_spec p w () p_pos).2.2.2.1.1 h) 0 1 hw.1 hw.2)

-- Several penalties: the penalized objective is largest exactly at the tilted geometric mean.
example (r : Unit × Fin 3 → ℝ) (δ : PMF (Fin 3)) :
    (∑ y, (δ y).toReal * r ((), y) -
        ∑ i, 1 * (w i).toReal * (klDiv δ.toMeasure (p i ()).toMeasure).toReal ≤
      1 * log (partitionFunction r (geomMean p w) 1 ()) + 1 * log (geomNormalizer p w ())) ∧
    (∑ y, (δ y).toReal * r ((), y) -
        ∑ i, 1 * (w i).toReal * (klDiv δ.toMeasure (p i ()).toMeasure).toReal =
      1 * log (partitionFunction r (geomMean p w) 1 ()) + 1 * log (geomNormalizer p w ()) ↔
        δ = optimalPolicy r (geomMean p w) 1 ()) :=
  (geomMean_spec p w () p_pos).2.2.2.2 r one_pos δ

-- The mixture is the only law that minimizes the mean divergence from the two models.
example (δ : PMF (Fin 3)) :
    ∑ i, w i * klDiv (p i ()).toMeasure (mixture p w ()).toMeasure ≤
      ∑ i, w i * klDiv (p i ()).toMeasure δ.toMeasure ∧
    (∑ i, w i * klDiv (p i ()).toMeasure (mixture p w ()).toMeasure =
      ∑ i, w i * klDiv (p i ()).toMeasure δ.toMeasure ↔ δ = mixture p w ()) :=
  (mixture_spec p w ()).2.2 δ

-- The answer that the first model nearly rejects: at most `(3/50)^(1/2) / Z` under the geometric
-- mean, at least `(1/2) (27/50)` under the mixture, from the second model.
example : (geomMean p w () 2).toReal * geomNormalizer p w () ≤ (p 0 () 2).toReal ^ (w 0).toReal ∧
    (w 1).toReal * (p 1 () 2).toReal ≤ (mixture p w () 2).toReal :=
  ⟨(geomMean_veto_mixture_keep p w () p_pos 0 2).1, (geomMean_veto_mixture_keep p w () p_pos 1 2).2⟩

end Cslib.MachineLearning.SeveralReferencePoliciesTests
