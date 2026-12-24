/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.TimeSeries.RandomWalkMaximumLimit
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

/-! # The half-normal approximation for a skew lattice walk and its Lindley endpoint -/

open MeasureTheory ProbabilityTheory ProbabilityTheory.ReflectedWalk Filter Real Set Topology
open scoped ENNReal NNReal
namespace MathlibExtTest.Probability.RandomWalkMaximumLimit

private noncomputable abbrev p : unitInterval := ⟨1 / 3, by constructor <;> norm_num⟩
private noncomputable abbrev ν := bernoulliMeasure (2 : ℝ) (-1) p
private noncomputable abbrev P := Measure.infinitePi (fun _ : ℕ ↦ ν)
private abbrev X (n : ℕ) (ω : ℕ → ℝ) := ω n
private abbrev M (n : ℕ) (ω : ℕ → ℝ) := prefixMax (List.ofFn fun i : Fin n ↦ X i.val ω)

private lemma law (n : ℕ) : HasLaw (X n) ν P :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) n).hasLaw
private lemma indep : iIndepFun X P :=
  iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)
private lemma ltwo : MemLp (X 0) 2 P := by
  apply ((law 0).identDistrib (HasLaw.id (μ := ν))).memLp_iff.2
  apply MemLp.of_bound measurable_id.aestronglyMeasurable 2
  have h : ν {x : ℝ | x = 2 ∨ x = -1} = 1 := bernoulliMeasure_apply_of_mem_of_mem p
    ((measurableSet_singleton _).union (measurableSet_singleton _)) (Or.inl rfl) (Or.inr rfl)
  filter_upwards [(mem_ae_iff_prob_eq_one (μ := ν) (s := {x : ℝ | x = 2 ∨ x = -1})
    ((measurableSet_singleton _).union (measurableSet_singleton _))).2 h] with x hx
  rcases hx with rfl | rfl <;> norm_num
private lemma mean : (∫ ω, X 0 ω ∂P) = 0 := by
  rw [(law 0).integral_eq, integral_bernoulliMeasure]; norm_num [p, smul_eq_mul]
private lemma var_eq : variance (X 0) P = 2 := by
  rw [variance_eq_sub ltwo, mean]
  have h := (law 0).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  change (∫ ω, X 0 ω ^ 2 ∂P) = _ at h
  change (∫ ω, X 0 ω ^ 2 ∂P) - 0 ^ 2 = 2
  rw [h, integral_bernoulliMeasure]; norm_num [p, smul_eq_mul]
private lemma approx (ε : ℝ) (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, 0 ≤ y →
    |P.real {ω | M n ω ≤ √2 * √n * y} - LocalSimilarity.halfNormalCDF y| < ε :=
  prefixMax_halfNormal_uniform P X (√2) (by positivity) indep
    (fun i ↦ (law i).identDistrib (law 0)) ltwo mean
    (var_eq.trans (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm) ε he

-- The maximum has a substantial atom at zero after one step. Uniform convergence
-- includes the boundary y=0, so this atom eventually disappears.
example : P.real {ω | M 1 ω = 0} = 2 / 3 ∧
    Tendsto (fun n : ℕ ↦ P.real {ω | M n ω = 0}) atTop (𝓝 0) := by
  have he : {ω | M 1 ω = 0} = {ω | X 0 ω ≤ 0} := by ext ω; simp [M, List.ofFn_succ]
  have hb := (law 0).measureReal_eq (p := (· ≤ 0)) measurableSet_Iic
  constructor
  · rw [he, hb, measureReal_def]
    change ((bernoulliMeasure (2 : ℝ) (-1) p) (Iic (0 : ℝ))).toReal = _
    rw [bernoulliMeasure_apply_of_notMem_of_mem p measurableSet_Iic (by norm_num) (by norm_num)]
    norm_num [p, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  · have h0 : LocalSimilarity.halfNormalCDF 0 = 0 := by
      have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      simp [LocalSimilarity.halfNormalCDF, measureReal_def]
    have hpos (n : ℕ) (ω : ℕ → ℝ) : 0 ≤ M n ω := by
      simpa using (sum_le_prefixMax_of_prefix (R := ℝ)
        (List.nil_prefix : [] <+: (List.ofFn fun i : Fin n ↦ X i.val ω)))
    rw [Metric.tendsto_nhds]; intro ε hε; filter_upwards [approx ε hε] with n hn
    have hadd := hn 0 le_rfl; simp only [mul_zero, h0, sub_zero] at hadd
    have hs : {ω | M n ω = 0} = {ω | M n ω ≤ 0} := by
      ext ω; exact ⟨le_of_eq, fun hh ↦ le_antisymm hh (hpos _ _)⟩
    simpa only [Real.dist_eq, sub_zero, hs] using hadd

-- The uniform cutoff also works for a varying threshold and the reflected endpoint;
-- no Gaussian inequality at a fixed small horizon is used.
example (y : ℕ → ℝ) (hy : ∀ n, 0 ≤ y n) :
    Tendsto (fun n : ℕ ↦ P.real {ω | endpoint (List.ofFn fun i : Fin n ↦ X i.val ω) ≤
      √2 * √n * y n} - LocalSimilarity.halfNormalCDF (y n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε; filter_upwards [approx ε hε] with n hn
  have h := identDistrib_endpoint_prefixMax (fun i : Fin n ↦ X i.val)
    (indep.precomp Fin.val_injective) (fun i j ↦ (law i.val).identDistrib (law j.val))
  have he := congrArg ENNReal.toReal
    (h.measure_mem_eq (s := Set.Iic (√2 * √n * y n)) measurableSet_Iic)
  change P.real {ω | endpoint (List.ofFn fun i : Fin n ↦ X i.val ω) ≤ _} =
    P.real {ω | M n ω ≤ _} at he
  rw [Real.dist_eq, sub_zero, he]; exact hn _ (hy _)

end MathlibExtTest.Probability.RandomWalkMaximumLimit
