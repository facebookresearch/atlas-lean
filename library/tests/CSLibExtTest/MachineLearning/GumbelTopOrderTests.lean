/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GumbelTopOrder
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tests for the order of scores with Gumbel noise

* A probability space with three independent standard Gumbel variables, the coordinates of a
  product measure; every hypothesis of the theorems is proved for it.
* Three answers with weights $e^{v_k} = 3, 2, 1$: the order $(0, 1, 2)$ has probability $1/3$,
  the two largest values are those of $2$ and $0$, in this order, with probability $1/10$, the
  event of a list with a repetition, which asks for distinct answers, has probability $0$, and the
  probabilities of the six orders sum to $1$.
* The case $k = 1$ gives the logit choice probabilities of
  `ProbabilityTheory.logit_choice_of_gumbelCDF`.
-/

namespace Cslib.MachineLearning.GumbelTopOrder.Tests

open MeasureTheory ProbabilityTheory Real Finset Filter Cslib.Crypto.Privacy

-- The standard Gumbel distribution function is continuous.
private theorem continuous_gumbel : Continuous (gumbelCDF 0 1) := by
  unfold gumbelCDF
  fun_prop

-- The standard Gumbel distribution function as a Stieltjes function.
private noncomputable def gumbelStieltjes : StieltjesFunction ℝ where
  toFun := gumbelCDF 0 1
  mono' := (strictMono_gumbelCDF 0 one_pos).monotone
  right_continuous' _ := continuous_gumbel.continuousWithinAt

-- Its limit at the left is `0`.
private theorem tendsto_gumbel_atBot : Tendsto gumbelStieltjes atBot (nhds 0) := by
  change Tendsto (fun x : ℝ => exp (-exp (-(x - 0) / 1))) atBot (nhds 0)
  have h : Tendsto (fun x : ℝ => -(x - 0) / 1) atBot atTop := by
    simpa using tendsto_neg_atBot_atTop
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp h))

-- Its limit at the right is `1`.
private theorem tendsto_gumbel_atTop : Tendsto gumbelStieltjes atTop (nhds 1) := by
  change Tendsto (fun x : ℝ => exp (-exp (-(x - 0) / 1))) atTop (nhds 1)
  have h : Tendsto (fun x : ℝ => -(x - 0) / 1) atTop atBot := by
    simpa using tendsto_neg_atTop_atBot
  have h3 : Tendsto (fun x : ℝ => -exp (-(x - 0) / 1)) atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp h).neg
  have h4 := (continuous_exp.tendsto 0).comp h3
  rw [exp_zero] at h4
  exact h4

-- The standard Gumbel law.
private noncomputable def gumbelLaw : Measure ℝ := gumbelStieltjes.measure

-- The standard Gumbel law is a probability measure.
private instance isProbabilityMeasure_gumbelLaw : IsProbabilityMeasure gumbelLaw :=
  ⟨by rw [gumbelLaw, StieltjesFunction.measure_univ _ tendsto_gumbel_atBot tendsto_gumbel_atTop]
      norm_num⟩

-- Its distribution function is the Gumbel distribution function.
private theorem cdf_gumbelLaw (x : ℝ) : cdf gumbelLaw x = gumbelCDF 0 1 x := by
  rw [gumbelLaw, cdf_measure_stieltjesFunction _ tendsto_gumbel_atBot tendsto_gumbel_atTop]
  rfl

-- Three independent standard Gumbel variables: the coordinates of a product measure.
private noncomputable def P3 : Measure (Fin 3 → ℝ) := Measure.pi fun _ => gumbelLaw

-- The coordinates are independent.
private theorem hind3 : iIndepFun (fun (k : Fin 3) (ω : Fin 3 → ℝ) => ω k) P3 :=
  iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id

-- Each coordinate has the standard Gumbel law.
private theorem hcdf3 (k : Fin 3) (x : ℝ) :
    cdf (P3.map fun ω => ω k) x = gumbelCDF 0 1 x := by
  unfold P3
  rw [show (fun ω : Fin 3 → ℝ => ω k) = Function.eval k from rfl,
    (measurePreserving_eval (fun _ : Fin 3 => gumbelLaw) k).map_eq, cdf_gumbelLaw]

-- The scores with weights `3, 2, 1`.
private noncomputable def v3 (k : Fin 3) : ℝ := log (![3, 2, 1] k)

-- The weights of the three scores.
private theorem exp_v3 (k : Fin 3) : exp (v3 k / 1) = ![3, 2, 1] k := by
  rw [div_one, v3, exp_log]
  fin_cases k <;> norm_num

-- The coordinates are measurable.
private theorem hmeas3 (k : Fin 3) : Measurable fun ω : Fin 3 → ℝ => ω k :=
  measurable_pi_apply k

-- Small sets of `Fin 3`.
private theorem erase_zero : (univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide

private theorem erase_one : ({1, 2} : Finset (Fin 3)).erase 1 = {2} := by decide

private theorem erase_two : (univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide

/-- With independent standard Gumbel noise on the scores $\log 3$, $\log 2$, $0$, the order of the
three perturbed scores is $(0, 1, 2)$ with probability $1/3$. -/
theorem order_probability :
    P3.real {ω | IsTopOrder (fun k => v3 k + ω k) [0, 1, 2]} = 1 / 3 := by
  have h := measureReal_isTopOrder v3 (fun (k : Fin 3) (ω : Fin 3 → ℝ) => ω k) hmeas3 hind3 hcdf3
  beta_reduce at h
  rw [h]
  simp only [drawProb, orderedDrawProb_cons, orderedDrawProb_nil, mem_univ, ↓reduceIte, exp_v3,
    erase_zero, erase_one, Fin.sum_univ_three, mem_insert, mem_singleton]
  norm_num [sum_pair, Finset.erase_singleton]

/-- With the same noise, the two largest perturbed scores are those of $2$ and $0$, in this
order, with probability $1/10$. -/
theorem prefix_probability :
    P3.real {ω | IsTopOrder (fun k => v3 k + ω k) [2, 0]} = 1 / 10 := by
  have h := measureReal_isTopOrder v3 (fun (k : Fin 3) (ω : Fin 3 → ℝ) => ω k) hmeas3 hind3 hcdf3
  beta_reduce at h
  rw [h]
  simp only [drawProb, orderedDrawProb_cons, orderedDrawProb_nil, mem_univ, ↓reduceIte, exp_v3,
    erase_two, Fin.sum_univ_three, mem_insert, mem_singleton]
  norm_num [sum_pair]

/-- The event of the list $(1, 1)$, which asks for distinct answers, has probability $0$. -/
theorem repetition_probability :
    P3.real {ω | IsTopOrder (fun k => v3 k + ω k) [1, 1]} = 0 := by
  have h := measureReal_isTopOrder v3 (fun (k : Fin 3) (ω : Fin 3 → ℝ) => ω k) hmeas3 hind3 hcdf3
  beta_reduce at h
  rw [h]
  simp [drawProb, orderedDrawProb_cons]

/-- With the same noise, the probabilities of the six strict orders sum to $1$. -/
theorem orders_sum :
    ∑ τ : Equiv.Perm (Fin 3), P3.real {ω | ∀ k j : Fin 3, k < j →
      v3 (τ j) + ω (τ j) < v3 (τ k) + ω (τ k)} = 1 :=
  (measureReal_order_eq_plackettLuce v3 (fun (k : Fin 3) (ω : Fin 3 → ℝ) => ω k) hmeas3 hind3
    hcdf3).2

/-- **The case $k = 1$: logit choice probabilities.** For independent shocks with distribution
function $\exp(-e^{-x/\sigma})$ on a finite set $K$ and real scores $v_k$, the probability that
$v_l + \varepsilon_l < v_k + \varepsilon_k$ for every $l \ne k$ is
$e^{v_k/\sigma} / \sum_l e^{v_l/\sigma}$. -/
theorem logit_choice {Ω K : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype K]
    [DecidableEq K] {σ : ℝ} (v : K → ℝ) (ε : K → Ω → ℝ) (hmeas : ∀ k, Measurable (ε k))
    (hind : iIndepFun ε P) (hcdf : ∀ k x, cdf (P.map (ε k)) x = gumbelCDF 0 σ x) (k : K) :
    P.real {ω | ∀ l, l ≠ k → v l + ε l ω < v k + ε k ω} =
      exp (v k / σ) / ∑ l, exp (v l / σ) := by
  have h := measureReal_isTopOrder v ε hmeas hind hcdf [k]
  have hset : {ω | ∀ l, l ≠ k → v l + ε l ω < v k + ε k ω} =
      {ω | IsTopOrder (fun j => v j + ε j ω) [k]} := by
    ext ω
    simp [IsTopOrder, IsTopOrderOn]
  rw [hset, h]
  simp [drawProb, orderedDrawProb_cons, orderedDrawProb_nil]

end Cslib.MachineLearning.GumbelTopOrder.Tests
