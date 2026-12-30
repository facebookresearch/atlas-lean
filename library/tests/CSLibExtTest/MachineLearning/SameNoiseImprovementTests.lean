/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.SameNoiseImprovement
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic

/-!
# Tests for choosing with the same noise

* Three actions with scores $(0, 1, 2)$ and values $(4, 2, 0)$: the action of largest score has
  value $0$, the action of largest score plus value has value $4$.
* More weight: with the same scores and values, weight $1/4$ chooses action $2$ and weight $1$
  chooses action $0$.
* More candidates: four actions with scores $(3, 2, 1, 0)$ and values $(0, 2, 3, 9)$; the
  choice among the two largest scores has value $2$, a choice among the three largest has value
  at least $2$, and every hypothesis is proved.
* Without the condition on the scores, more candidates can give a worse action: scores
  $(0, 1, 2)$, values $(5, 9/2, 0)$, candidates $\{0, 2\}$ and then all three actions.
* Independent Gumbel noises exist, so the coupling applies: on a product of Gumbel laws the
  action of largest logit plus noise has the softmax law.
-/

open Real Finset Filter Topology MeasureTheory ProbabilityTheory
open Cslib.MachineLearning.SameNoiseImprovement

namespace CSLibExtTest.MachineLearning.SameNoiseImprovement

/-- **Three actions.** With scores $(0, 1, 2)$ and values $(4, 2, 0)$, the action of largest score
is $2$, the action of largest score plus value is $0$, and the value does not decrease. -/
theorem three_actions : ![(4 : ℝ), 2, 0] 2 ≤ ![(4 : ℝ), 2, 0] 0 := by
  refine same_noise_improvement (z := ![(0 : ℝ), 1, 2]) (σ := id) strictMono_id
    (C := Set.univ) (Set.mem_univ _) (fun b _ => ?_) (Set.mem_univ _) fun b _ => ?_
  · fin_cases b <;> norm_num
  · fin_cases b <;> norm_num

/-- **More weight on the values.** With scores $(0, 1, 2)$ and values $(4, 2, 0)$, the choice
with weight $1/4$ on the values is $2$ and the choice with weight $1$ is $0$, of larger value. -/
theorem more_weight : ![(4 : ℝ), 2, 0] 2 ≤ ![(4 : ℝ), 2, 0] 0 := by
  refine more_weight_improvement (z := ![(0 : ℝ), 1, 2]) (c := 1 / 4) (c' := 1) (by norm_num)
    (C := Set.univ) (Set.mem_univ _) (fun b _ => ?_) (Set.mem_univ _) fun b _ => ?_
  · fin_cases b <;> norm_num
  · fin_cases b <;> norm_num

/-- **More candidates, with the condition on the scores.** Four actions with scores
$(3, 2, 1, 0)$ and values $(0, 2, 3, 9)$: the unique choice of score plus value among the two
largest scores is $1$, the action $2$ is a choice among the three largest, and its value is at
least that of $1$. -/
theorem more_candidates :
    ![(0 : ℝ), 2, 3, 9] 1 ≤ ![(0 : ℝ), 2, 3, 9] 2 := by
  have hsub : ({0, 1} : Set (Fin 4)) ⊆ {0, 1, 2} := by
    intro x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  refine more_candidates_improvement (z := ![(3 : ℝ), 2, 1, 0]) (σ := id) strictMono_id
    hsub (fun b hb x hx => ?_) (by simp) (fun b hb hne => ?_) (by simp) fun b hb => ?_
  · simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hb hx
    obtain ⟨hb1 | hb1 | hb1, hb2⟩ := hb
    · exact absurd (Or.inl hb1) hb2
    · exact absurd (Or.inr hb1) hb2
    · rcases hx with rfl | rfl <;> subst hb1 <;> norm_num
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl
    · norm_num
    · exact absurd rfl hne
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl <;> norm_num

/-- **The condition on the scores cannot be dropped.** With scores $(0, 1, 2)$, values
$(5, 9/2, 0)$ and the identity as weight: the unique choice among the candidates $\{0, 2\}$ is $0$,
with value $5$; the choice among all three actions is $1$, with value $9/2 < 5$; and the score of
the added candidate $1$ exceeds that of the candidate $0$. -/
theorem more_candidates_counterexample :
    (∀ b ∈ ({0, 2} : Set (Fin 3)), b ≠ 0 →
      ![(0 : ℝ), 1, 2] b + ![(5 : ℝ), 9 / 2, 0] b < ![(0 : ℝ), 1, 2] 0 + ![(5 : ℝ), 9 / 2, 0] 0) ∧
    (∀ b, ![(0 : ℝ), 1, 2] b + ![(5 : ℝ), 9 / 2, 0] b ≤
      ![(0 : ℝ), 1, 2] 1 + ![(5 : ℝ), 9 / 2, 0] 1) ∧
    ![(5 : ℝ), 9 / 2, 0] 1 < ![(5 : ℝ), 9 / 2, 0] 0 ∧
    ![(0 : ℝ), 1, 2] 0 < ![(0 : ℝ), 1, 2] 1 := by
  refine ⟨fun b hb hne => ?_, fun b => ?_, by norm_num, by norm_num⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl
    · exact absurd rfl hne
    · norm_num
  · fin_cases b <;> norm_num

/-! ### Independent Gumbel noises -/

/-- The Gumbel distribution function of location `0` and scale `1`, as a Stieltjes function. -/
noncomputable def gumbelStieltjes : StieltjesFunction ℝ where
  toFun := gumbelCDF 0 1
  mono' := (strictMono_gumbelCDF 0 one_pos).monotone
  right_continuous' x := by
    unfold gumbelCDF
    exact Continuous.continuousWithinAt (by fun_prop)

/-- The Gumbel law of location `0` and scale `1`. -/
noncomputable def gumbelLaw : Measure ℝ := gumbelStieltjes.measure

/-- The Gumbel distribution function tends to `0` at `-∞`. -/
theorem tendsto_gumbelCDF_atBot : Tendsto (gumbelCDF 0 1) atBot (𝓝 0) := by
  unfold gumbelCDF
  simp only [sub_zero, div_one]
  exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_exp_atTop.comp tendsto_neg_atBot_atTop))

/-- The Gumbel distribution function tends to `1` at `+∞`. -/
theorem tendsto_gumbelCDF_atTop : Tendsto (gumbelCDF 0 1) atTop (𝓝 1) := by
  unfold gumbelCDF
  simp only [sub_zero, div_one]
  have h := tendsto_exp_neg_atTop_nhds_zero.neg
  rw [neg_zero] at h
  have := (continuous_exp.tendsto 0).comp h
  rw [exp_zero] at this
  exact this

/-- The distribution function of the Gumbel law. -/
theorem cdf_gumbelLaw : cdf gumbelLaw = gumbelCDF 0 1 := by
  have := cdf_measure_stieltjesFunction gumbelStieltjes tendsto_gumbelCDF_atBot
    tendsto_gumbelCDF_atTop
  exact congrArg (fun f : StieltjesFunction ℝ => (f : ℝ → ℝ)) this

instance : IsProbabilityMeasure gumbelLaw :=
  gumbelStieltjes.isProbabilityMeasure tendsto_gumbelCDF_atBot tendsto_gumbelCDF_atTop

/-- **Independent Gumbel noises.** On the product of three Gumbel laws, the coordinates are
independent Gumbel noises; hence, by the coupling, for logits $\ell$ the action of largest
$\ell + G$ is $a$ with probability the softmax of $\ell$ at $a$. -/
theorem gumbel_noises_exist (ℓ : Fin 3 → ℝ) (a : Fin 3) :
    (Measure.pi fun _ : Fin 3 => gumbelLaw).real
      {ω | ∀ b, b ≠ a → ℓ b + ω b < ℓ a + ω a} = softmax ℓ a := by
  have hmap : ∀ k : Fin 3, (Measure.pi fun _ : Fin 3 => gumbelLaw).map (fun ω => ω k) =
      gumbelLaw := fun k => by
    rw [show (fun ω : Fin 3 → ℝ => ω k) = Function.eval k from rfl, Measure.pi_map_eval]
    simp
  exact (gumbel_coupling (P := Measure.pi fun _ : Fin 3 => gumbelLaw) ℓ ℓ le_rfl
    (fun k ω => ω k) (fun k => measurable_pi_apply k)
    (iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id)
    fun k x => by rw [hmap k, cdf_gumbelLaw]).1 a

end CSLibExtTest.MachineLearning.SameNoiseImprovement
