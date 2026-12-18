/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.KakutaniProduct
import MathlibExt.Probability.Statistics.Contiguity
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic

/-! # Finite changes and infinite Gaussian translations -/

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal NNReal
open MathlibExt.Probability.HellingerDistance

namespace MathlibExtTest.Probability.KakutaniProduct

-- A single dominated replacement suffices for domination of products. Non-equivalence
-- in that single coordinate nevertheless survives projection of the product laws.
example {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ν ≪ μ) (hn : ¬ μ ≪ ν) :
    let Q (i : ℕ) := if i = 0 then ν else μ
    (Measure.infinitePi Q ≪ Measure.infinitePi (fun _ : ℕ ↦ μ)) ∧
      ¬ Measure.infinitePi (fun _ : ℕ ↦ μ) ≪ Measure.infinitePi Q := by
  intro Q
  have (i : ℕ) : IsProbabilityMeasure (Q i) := by dsimp [Q]; split <;> infer_instance
  have hq (i) : Q i ≪ μ := by dsimp [Q]; split <;> first | exact h | rfl
  have k := kakutani_product_hellinger (fun _ : ℕ ↦ μ) Q hq
  constructor
  · apply k.1.2
    apply summable_of_ne_finset_zero (s := {0}); intro i hi
    simp only [Finset.mem_singleton] at hi; simp [Q, hi, hellingerDist_self]
  · intro ha; apply hn
    have hh := ha.map (measurable_pi_apply 0)
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval] at hh
    simpa [Q] using hh

private lemma affinity (b : ℝ) :
    (∫ x, √(((gaussianReal b 1).rnDeriv (gaussianReal 0 1) x).toReal) ∂gaussianReal 0 1) =
      exp (-(b ^ 2) / 8) := by
  let μ := gaussianReal 0 1
  let f (x : ℝ) := ENNReal.ofReal (exp (b * x - b ^ 2 / 2))
  have hf : Measurable f := by dsimp [f]; fun_prop
  have he : μ.withDensity f = gaussianReal b 1 := by
    simpa [μ, f] using MathlibExt.Probability.Statistics.Contiguity.gaussianReal_withDensity_exp b 1
  have hr := Measure.rnDeriv_withDensity μ hf; rw [he] at hr
  have hz : (fun x ↦ √(((gaussianReal b 1).rnDeriv μ x).toReal)) =ᵐ[μ]
      (fun x ↦ exp (-(b ^ 2) / 4) * exp ((b / 2) * x)) := by
    filter_upwards [hr] with x hx; rw [hx]; dsimp only [f]
    rw [ENNReal.toReal_ofReal (exp_pos _).le, ← Real.exp_add]
    apply (Real.sqrt_eq_iff_eq_sq (exp_pos _).le (exp_pos _).le).2
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  change (∫ x, √(((gaussianReal b 1).rnDeriv μ x).toReal) ∂μ) = _
  rw [integral_congr_ae hz, integral_const_mul]
  change _ * mgf id μ (b / 2) = _; rw [mgf_id_gaussianReal, ← Real.exp_add]; norm_num; ring

-- For a sequence of unit-variance normals, recover the sharp square-summability threshold.
example (b : ℕ → ℝ) :
    let μ := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
    let ν := Measure.infinitePi (fun i ↦ gaussianReal (b i) 1)
    (ν ≪ μ ↔ Summable (fun i ↦ b i ^ 2)) ∧ (ν ⟂ₘ μ ↔ ¬ Summable (fun i ↦ b i ^ 2)) := by
  intro μ ν
  have hac (i) : gaussianReal (b i) 1 ≪ gaussianReal 0 1 :=
    (gaussianReal_absolutelyContinuous _ one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' _ one_ne_zero)
  obtain ⟨a, _, ht, hd, hs⟩ := kakutani_product_dichotomy (fun _ : ℕ ↦ gaussianReal 0 1)
    (fun i ↦ gaussianReal (b i) 1) hac
  simp_rw [affinity, ← Real.exp_sum] at ht
  let V (n : ℕ) := ∑ i ∈ Finset.range n, b i ^ 2
  have he (n) : (∑ i ∈ Finset.range n, -(b i ^ 2) / 8) = -(V n) / 8 := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  simp_rw [he] at ht
  by_cases h : Summable (fun i ↦ b i ^ 2)
  · have hlim := Real.continuous_exp.continuousAt.tendsto.comp
      (h.hasSum.tendsto_sum_nat.neg.div_const 8)
    have ha := tendsto_nhds_unique ht hlim
    simpa [h, ha, exp_pos, (exp_pos _).ne'] using And.intro hd hs
  · have hlim : Tendsto V atTop atTop := (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun i ↦ sq_nonneg (b i))).1 h
    have hzero : Tendsto (fun n ↦ exp (-(V n) / 8)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (by
        simp_rw [neg_div]
        exact tendsto_neg_atTop_atBot.comp (hlim.atTop_div_const (by norm_num : (0 : ℝ) < 8)))
    have ha := tendsto_nhds_unique ht hzero
    simpa [h, ha] using And.intro hd hs

-- Replacing every fair coin by a point mass is strictly one-sided on each coordinate,
-- but the two infinite product laws are singular.
private noncomputable abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable abbrev fair := bernoulliMeasure false true half

open MathlibExt.Probability.TotalVariationDistance in
example : Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac false) ⟂ₘ
    Measure.infinitePi (fun _ : ℕ ↦ fair) := by
  classical
  have ac : Measure.dirac false ≪ fair := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hz ↦ ?_
    by_cases h : false ∈ s
    · have he : fair.real s = 0 := by simp [measureReal_def, hz]
      rw [bernoulliMeasure_real_apply half hs] at he
      by_cases h' : true ∈ s <;> norm_num [h, h', half] at he
    · simp [Measure.dirac_apply' _ hs, h]
  have ne : fair ≠ Measure.dirac false := by
    intro e
    have h := congrArg (fun ρ : Measure Bool ↦ ρ.real {false}) e
    norm_num [fair, bernoulliMeasure_real_apply half (.singleton false), half, measureReal_def,
      Measure.dirac_apply' _ (.singleton false)] at h
  have ht : 0 < totalVariationDist fair (Measure.dirac false) :=
    lt_of_le_of_ne totalVariationDist_nonneg
      (Ne.symm fun e ↦ ne (totalVariationDist_eq_zero_iff.mp e))
  have hpos := (div_pos ht (by positivity : 0 < √2)).trans_le
    (totalVariationDist_div_sqrt_two_le_hellingerDist fair (Measure.dirac false))
  apply (kakutani_product_hellinger (fun _ : ℕ ↦ fair) (fun _ ↦ Measure.dirac false)
    (fun _ ↦ ac)).2.1.mpr
  intro hs
  exact (sq_pos_of_pos hpos).ne' (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero)

end MathlibExtTest.Probability.KakutaniProduct
