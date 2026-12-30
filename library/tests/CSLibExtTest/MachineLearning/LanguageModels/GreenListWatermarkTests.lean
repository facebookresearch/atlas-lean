/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LanguageModels.GreenListWatermark
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the green-list watermark

Exact values on a vocabulary of $4$ tokens, with green sets of one token, so that $\gamma = 1/4$,
unless another size is given:

* with $\delta = \ln 3$, the mean green probability is $1/2$ for the uniform next-token law,
  $3/8$ for the law $(1/2, 1/2, 0, 0)$ and $1/4$ for a certain next token;
* with $\delta = \ln 3$ and the uniform law, the watermark of one green set has relative entropy
  $\ln 2 - (\ln 3)/2 = \ln(2/\sqrt 3)$ from the model;
* for every $\delta > 0$, the watermark of a green set $G$ is the only law $q$ that maximizes
  $q(G) - \mathrm{KL}(q \,\|\, p)/\delta$, by the theorem on the KL-regularized optimal policy;
* with $\delta = 2$, no next-token law has mean green probability above $e^2 / (e^2 + 3)$;
* for $\delta = 0$ the watermark is the model;
* without the watermark, a token of the law $(1/2, 1/2, 0, 0)$ is green with probability $1/2$ for
  green sets of two tokens, exactly one of two tokens is green with probability $3/8$, no token is
  green when the green sets are empty, and a text of $200$ tokens has at least $80$ green tokens
  with probability at most $e^{-9}$.

The examples for every $\delta > 0$ assume only that; every other hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.GreenListWatermark

open Cslib.MachineLearning.GreenListWatermark Cslib.MachineLearning.KLRegularizedReward
open Cslib.MachineLearning.VerifiableRewards Finset MeasureTheory InformationTheory
open scoped BigOperators ENNReal

-- The uniform law on $4$ tokens.
private noncomputable def uniform : PMF (Fin 4) :=
  PMF.ofFintype (fun _ => (4 : ℝ≥0∞)⁻¹) (by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

-- The law that puts mass one half on each of the first two tokens.
private noncomputable def twoHalves : PMF (Fin 4) :=
  PMF.ofFintype ![2⁻¹, 2⁻¹, 0, 0] (by
    simp [Fin.sum_univ_four, ENNReal.inv_two_add_inv_two])

-- The mass of a single token under a law on a finite set.
private theorem mass_singleton (p : PMF (Fin 4)) (i : Fin 4) :
    (p.toOuterMeasure ({i} : Finset (Fin 4))).toReal = (p i).toReal := by
  rw [PMF.toOuterMeasure_apply_finset, sum_singleton]

-- The tilt of the mass one quarter by three is one half.
private theorem tilt_quarter :
    (1 / 4 : ℝ) * Real.exp (Real.log 3) / ((1 / 4 : ℝ) * Real.exp (Real.log 3) + 1 - 1 / 4) =
      1 / 2 := by
  rw [Real.exp_log (by norm_num)]
  norm_num

/-- With $\delta = \ln 3$ and green sets of one of $4$ tokens, a uniform next token is green with
mean probability $1/2$. -/
example : 𝔼 G ∈ powersetCard 1 (univ : Finset (Fin 4)),
    ((watermark uniform (Real.log 3) G).toOuterMeasure G).toReal = 1 / 2 := by
  have h := (mean_green_eq_iff uniform (Real.log_pos (by norm_num : (1 : ℝ) < 3))
    (m := 1) (by norm_num) (by simp)).2.2 (fun y => by simp [uniform])
  rw [h]
  simp only [Fintype.card_fin, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  norm_num

/-- With $\delta = \ln 3$ and green sets of one of $4$ tokens, the law $(1/2, 1/2, 0, 0)$ gives a
mean green probability of $3/8$. -/
example : 𝔼 G ∈ powersetCard 1 (univ : Finset (Fin 4)),
    ((watermark twoHalves (Real.log 3) G).toOuterMeasure G).toReal = 3 / 8 := by
  rw [powersetCard_one, expect_eq_sum_div_card, sum_map, card_map]
  simp only [Function.Embedding.coeFn_mk, Fin.sum_univ_four, card_univ, Fintype.card_fin]
  simp only [(watermark_apply _ _ _).2, mass_singleton, twoHalves, PMF.ofFintype_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  norm_num

/-- With green sets of one of $4$ tokens, a certain next token is green with mean probability
$1/4$ at every $\delta > 0$. -/
example {δ : ℝ} (hδ : 0 < δ) : 𝔼 G ∈ powersetCard 1 (univ : Finset (Fin 4)),
    ((watermark (PMF.pure 0) δ G).toOuterMeasure G).toReal = 1 / 4 := by
  have h := (mean_green_eq_iff (PMF.pure (0 : Fin 4)) hδ (m := 1) (by norm_num) (by simp)).1.2
    ⟨0, PMF.pure_apply_self _⟩
  rw [h]
  norm_num

-- The reward of a green set takes the values 0 and 1.
private theorem indicator_cases (z : Finset (Fin 4) × Fin 4) :
    (z.1 : Set (Fin 4)).indicator 1 z.2 = (0 : ℝ) ∨
      (z.1 : Set (Fin 4)).indicator 1 z.2 = (1 : ℝ) := by
  by_cases h : z.2 ∈ (z.1 : Set (Fin 4)) <;> simp [h]

-- The tokens of reward 1 are the green tokens.
private theorem setOf_indicator_eq_one (G : Finset (Fin 4)) :
    {y | ((G, y).1 : Set (Fin 4)).indicator (1 : Fin 4 → ℝ) (G, y).2 = 1} =
      (G : Set (Fin 4)) := by
  ext y
  by_cases h : y ∈ (G : Set (Fin 4)) <;> simp [h]

/-- With $\delta = \ln 3$, the watermark of the green set $\{0\}$ of the uniform law on $4$
tokens has relative entropy $\ln 2 - (\ln 3)/2$ from it. -/
example : (klDiv (watermark uniform (Real.log 3) {0}).toMeasure uniform.toMeasure : EReal) =
    ((Real.log 2 - Real.log 3 / 2 : ℝ) : EReal) := by
  have h3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hx : (uniform.toOuterMeasure (({0} : Finset (Fin 4)) : Set (Fin 4))).toReal = 1 / 4 := by
    rw [mass_singleton]
    simp [uniform]
  have h := klDiv_optimalPolicy_of_binary indicator_cases (fun _ => uniform) (Real.log 3)⁻¹ {0}
  rw [setOf_indicator_eq_one, hx, show 1 / (Real.log 3)⁻¹ = Real.log 3 by rw [one_div, inv_inv],
    Real.exp_log (by norm_num : (0 : ℝ) < 3),
    show (1 : ℝ) - 1 / 4 + 1 / 4 * 3 = 3 / 2 by norm_num] at h
  rw [watermark, h, EReal.coe_eq_coe_iff, Real.log_div (by norm_num) (by norm_num)]
  field_simp
  ring

/-- For $\delta > 0$, the watermark of a green set $G$ of $4$ tokens is the only law $q$ that
maximizes $q(G) - \mathrm{KL}(q \,\|\, p)/\delta$, by the optimality of the exponential tilt. -/
example {δ : ℝ} (hδ : 0 < δ) (p q : PMF (Fin 4)) (G : Finset (Fin 4)) :
    let J := promptObjective
      (fun z : Finset (Fin 4) × Fin 4 => (z.1 : Set (Fin 4)).indicator 1 z.2) (fun _ => p) δ⁻¹ G
    J q ≤ J (watermark p δ G) ∧ (J q = J (watermark p δ G) ↔ q = watermark p δ G) := by
  intro J
  have hβ : (0 : ℝ) < δ⁻¹ := inv_pos.2 hδ
  simp only [J]
  rw [(promptObjective_eq_iff _ (fun _ => p) hβ G (watermark p δ G)).2 rfl]
  exact ⟨promptObjective_le _ (fun _ => p) hβ G q, promptObjective_eq_iff _ (fun _ => p) hβ G q⟩

/-- With $\delta = 2$ and green sets of one of $4$ tokens, every next-token law has mean green
probability at most $e^2 / (e^2 + 3)$. -/
example (p : PMF (Fin 4)) : 𝔼 G ∈ powersetCard 1 (univ : Finset (Fin 4)),
    ((watermark p 2 G).toOuterMeasure G).toReal ≤ Real.exp 2 / (Real.exp 2 + 3) := by
  have h := (mean_green_bounds p (by norm_num : (0 : ℝ) ≤ 2) (m := 1) (by simp)).2
  refine h.trans_eq ?_
  simp only [Fintype.card_fin]
  have : Real.exp 2 + 3 ≠ 0 := by positivity
  field_simp
  ring

/-- For $\delta = 0$ the watermark is the next-token law itself. -/
example (p : PMF (Fin 4)) (G : Finset (Fin 4)) (y : Fin 4) :
    (watermark p 0 G y).toReal = (p y).toReal := by
  rw [(watermark_apply p 0 G).1 y]
  simp

/-- Without the watermark, a token of the law $(1/2, 1/2, 0, 0)$ is green with probability $1/2$
for a green set drawn uniformly among the sets of two of $4$ tokens. -/
example : 𝔼 G ∈ powersetCard 2 (univ : Finset (Fin 4)),
    (twoHalves.toOuterMeasure G).toReal = 1 / 2 := by
  rw [mean_green_of_unmarked twoHalves (by simp)]
  norm_num

/-- Without the watermark and with green sets of one of $4$ tokens, exactly one of two tokens is
green with probability $3/8$. -/
example (y : Fin 2 → Fin 4) :
    (Measure.pi fun _ : Fin 2 =>
      Measure.uniformOfFinset (powersetCard 1 (univ : Finset (Fin 4)))).real
        {ω | #{t | y t ∈ ω t} = 1} = 3 / 8 := by
  rw [(green_count_of_unmarked (m := 1) (by simp) y).1 1]
  norm_num

/-- With empty green sets, no token of a text of $T$ tokens is green. -/
example {T : ℕ} (y : Fin T → Fin 4) :
    (Measure.pi fun _ : Fin T =>
      Measure.uniformOfFinset (powersetCard 0 (univ : Finset (Fin 4)))).real
        {ω | #{t | y t ∈ ω t} = 0} = 1 := by
  rw [(green_count_of_unmarked (m := 0) (by simp) y).1 0]
  simp

/-- Without the watermark and with green sets of one of $4$ tokens, a text of $200$ tokens has at
least $80$ green tokens with probability at most $e^{-9}$. -/
example (y : Fin 200 → Fin 4) :
    (Measure.pi fun _ : Fin 200 =>
      Measure.uniformOfFinset (powersetCard 1 (univ : Finset (Fin 4)))).real
        {ω | (80 : ℝ) ≤ #{t | y t ∈ ω t}} ≤ Real.exp (-9) := by
  have h := (green_count_of_unmarked (m := 1) (by simp) y).2 30 (by norm_num)
  simp only [Fintype.card_fin] at h
  convert h using 4
  · norm_num
  · norm_num

end CSLibExtTest.MachineLearning.GreenListWatermark
