/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.PairwiseClosureExactness
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Tests for the exactness of the pairwise closure

The theorem is applied to the `3`-regular law with an explicit degree sequence, to binomial,
Poisson and negative binomial laws, to the Bernoulli endpoint, to laws that are not of Poisson type,
and to graphs with all degrees equal to one.
-/

namespace DomainsTest.Biology.Epidemiology.PairwiseClosureExactness

open MeasureTheory ProbabilityTheory MathlibExt.Probability Filter
open WantedExt.Biology.PoissonTypeDegreeDistributionsWanted
open WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
open WantedExt.Biology.PairwiseClosureExactnessWanted
open scoped Topology

/-- The generating function of the `3`-regular degree law. -/
private lemma pgf_three : pgf id (Measure.dirac 3 : Measure ℕ) = fun u : ℝ => u ^ 3 := by
  ext u
  simp [pgf]

/-- The mean of the `3`-regular degree law. -/
private lemma psi_three : ψ₁ (Measure.dirac 3 : Measure ℕ) 1 = 3 := by
  have h := (hasDerivAt_pow 3 (1 : ℝ)).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc_zero_one (1 : ℝ) ⟨zero_le_one, le_rfl⟩)
  rw [ψ₁, pgf_three, h]
  norm_num

/-- The `3`-regular graphs on `2 (j + 1)` vertices approximate the `3`-regular degree law. -/
private lemma approximation_three :
    DegreeApproximation (Measure.dirac 3 : Measure ℕ) (fun j => 2 * (j + 1)) fun _ _ => 3 := by
  refine ⟨fun j => ⟨Nat.mul_pos two_pos j.succ_pos, ?_⟩, ?_, fun k => ?_, ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact ⟨(j + 1) * 3, by ring⟩
  · exact tendsto_atTop_mono (fun j => by change j ≤ 2 * (j + 1); omega) tendsto_id
  · refine tendsto_const_nhds.congr fun j => ?_
    have hj : 2 * ((j : ℝ) + 1) ≠ 0 := by positivity
    by_cases h : 3 = k
    · subst h
      simp [measureReal_def, div_self hj]
    · simp [measureReal_def, h]
  · refine tendsto_const_nhds.congr fun j => ?_
    have hj : ((2 * (j + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    rw [integral_dirac, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hj]

section Regular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : (j : ℕ) → Ω → Matching (fun _ : Fin (2 * (j + 1)) => 3)}
  {X : (j : ℕ) → ℝ → Ω → Fin (2 * (j + 1)) → Fin 3}

/-- On `3`-regular graphs the closure is exact for `κ = 2 / 3`, not for `κ = 1`, and the four
systems are equivalent at `κ = 2 / 3`. -/
example (hSIR : ∀ j, ConfigurationSIR Ω P (2 * (j + 1)) (fun _ => 3) (G j) (X j) 2 1 (9 / 10)) :
    ExactClosure Ω P (fun j => 2 * (j + 1)) (fun _ _ => 3) G X (2 / 3) ∧
      ¬ ExactClosure Ω P (fun j => 2 * (j + 1)) (fun _ _ => 3) G X 1 ∧
      EquivalentSystems (Measure.dirac 3) (2 / 3) 2 1 (9 / 10) := by
  have key (κ : ℝ) (hκ : 0 ≤ κ) := pairwiseClosure_exactness Ω P (Measure.dirac 3) _ _ G X 2 1
    (9 / 10) κ (by norm_num) one_pos (by norm_num) hκ (by rw [psi_three]; norm_num)
    approximation_three hSIR (Or.inr ⟨3, by norm_num, fun u _ => by rw [pgf_three]⟩)
  have h1 := ((key (2 / 3) (by norm_num)).2.2.1 3 (by norm_num) rfl).2 (by norm_num)
  refine ⟨h1, fun h => ?_, (key (2 / 3) (by norm_num)).2.2.2.2.2.2.2 h1⟩
  have h2 := ((key 1 zero_le_one).2.2.1 3 (by norm_num) rfl).1 h
  norm_num at h2

end Regular

section Laws

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {size : ℕ → ℕ} {d : (j : ℕ) → Fin (size j) → ℕ} {G : (j : ℕ) → Ω → Matching (d j)}
  {X : (j : ℕ) → ℝ → Ω → Fin (size j) → Fin 3}

/-- One half as a point of the unit interval. -/
private noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- For the binomial law with four trials the coefficient is `3 / 4`. -/
example (hSIR : ∀ j, ConfigurationSIR Ω P (size j) (d j) (G j) (X j) 1 1 (1 / 2))
    (hd : DegreeApproximation (binomial 4 half) size d) (hm : 0 < ψ₁ (binomial 4 half) 1)
    (h0 : 0 < pgf id (binomial 4 half) 0) (h1 : 0 < ψ₁ (binomial 4 half) 0)
    (h2 : Integrable (fun k : ℕ => (k : ℝ) ^ 2) (binomial 4 half)) :
    ExactClosure Ω P size d G X (3 / 4) ∧ ¬ ExactClosure Ω P size d G X (1 / 2) := by
  have key (κ : ℝ) (hκ : 0 ≤ κ) := (pairwiseClosure_exactness Ω P (binomial 4 half) size d G X 1 1
    (1 / 2) κ one_pos one_pos (by norm_num) hκ hm hd hSIR (Or.inl ⟨h0, h1, h2⟩)).2.1 4 half
      (by norm_num) (by norm_num [half]) rfl
  refine ⟨(key _ (by norm_num)).2 (by norm_num), fun h => ?_⟩
  have := (key _ (by norm_num)).1 h
  norm_num at this

/-- For the Poisson law of rate two the coefficient is one. -/
example (hSIR : ∀ j, ConfigurationSIR Ω P (size j) (d j) (G j) (X j) 1 1 (1 / 2))
    (hd : DegreeApproximation (poissonMeasure 2) size d) (hm : 0 < ψ₁ (poissonMeasure 2) 1)
    (h0 : 0 < pgf id (poissonMeasure 2) 0) (h1 : 0 < ψ₁ (poissonMeasure 2) 0)
    (h2 : Integrable (fun k : ℕ => (k : ℝ) ^ 2) (poissonMeasure 2)) :
    ExactClosure Ω P size d G X 1 ∧ ¬ ExactClosure Ω P size d G X (3 / 4) := by
  have key (κ : ℝ) (hκ : 0 ≤ κ) := (pairwiseClosure_exactness Ω P (poissonMeasure 2) size d G X 1 1
    (1 / 2) κ one_pos one_pos (by norm_num) hκ hm hd hSIR (Or.inl ⟨h0, h1, h2⟩)).2.2.2.1 2
      two_pos rfl
  refine ⟨(key _ zero_le_one).2 rfl, fun h => ?_⟩
  have := (key _ (by norm_num)).1 h
  norm_num at this

/-- For the negative binomial law with `r = 2` and failure probability `1 / 3` the coefficient is
`3 / 2`. -/
example {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν : ν = negBinomialMeasure 2 (2 * (1 / 3) / (1 - 1 / 3)))
    (hSIR : ∀ j, ConfigurationSIR Ω P (size j) (d j) (G j) (X j) 1 1 (1 / 2))
    (hd : DegreeApproximation ν size d) (hm : 0 < ψ₁ ν 1) (h0 : 0 < pgf id ν 0) (h1 : 0 < ψ₁ ν 0)
    (h2 : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν) :
    ExactClosure Ω P size d G X (3 / 2) ∧ ¬ ExactClosure Ω P size d G X 1 := by
  have key (κ : ℝ) (hκ : 0 ≤ κ) := (pairwiseClosure_exactness Ω P ν size d G X 1 1
    (1 / 2) κ one_pos one_pos (by norm_num) hκ hm hd hSIR (Or.inl ⟨h0, h1, h2⟩)).2.2.2.2.1 2 (1 / 3)
      two_pos (by norm_num) (by norm_num) hν
  refine ⟨(key _ (by norm_num)).2 (by norm_num), fun h => ?_⟩
  have := (key _ zero_le_one).1 h
  norm_num at this

/-- For Bernoulli degrees the closure holds with coefficient zero. -/
example (hSIR : ∀ j, ConfigurationSIR Ω P (size j) (d j) (G j) (X j) 1 1 (1 / 2))
    (hd : DegreeApproximation (binomial 1 half) size d) (hm : 0 < ψ₁ (binomial 1 half) 1)
    (h0 : 0 < pgf id (binomial 1 half) 0) (h1 : 0 < ψ₁ (binomial 1 half) 0)
    (h2 : Integrable (fun k : ℕ => (k : ℝ) ^ 2) (binomial 1 half)) :
    ExactClosure Ω P size d G X 0 :=
  (pairwiseClosure_exactness Ω P (binomial 1 half) size d G X 1 1 (1 / 2) 0 one_pos one_pos
    (by norm_num) le_rfl hm hd hSIR (Or.inl ⟨h0, h1, h2⟩)).2.2.2.2.2.1 half (by norm_num [half]) rfl

/-- If the degree law is not of Poisson type, no coefficient makes the closure exact. -/
example {ν : Measure ℕ} [IsProbabilityMeasure ν] (hν : ∀ α κ, ¬ PoissonType ν α κ)
    (hSIR : ∀ j, ConfigurationSIR Ω P (size j) (d j) (G j) (X j) 1 1 (1 / 2))
    (hd : DegreeApproximation ν size d) (hm : 0 < ψ₁ ν 1) (h0 : 0 < pgf id ν 0) (h1 : 0 < ψ₁ ν 0)
    (h2 : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν) (κ : ℝ) (hκ : 0 ≤ κ) :
    ¬ ExactClosure Ω P size d G X κ := fun h => by
  obtain ⟨α, -, hα⟩ := (pairwiseClosure_exactness Ω P ν size d G X 1 1 (1 / 2) κ one_pos one_pos
    (by norm_num) hκ hm hd hSIR (Or.inl ⟨h0, h1, h2⟩)).1.1 h
  exact hν α κ hα

/-- When every vertex has degree one every `[ASI]` triple count vanishes. -/
example {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hSIR : ∀ j, ConfigurationSIR Ω P (size j) (d j) (G j) (X j) 1 1 (1 / 2))
    (hd : DegreeApproximation ν size d) (hm : 0 < ψ₁ ν 1)
    (hν : ∀ u ∈ Set.Icc (0 : ℝ) 1, pgf id ν u = u ^ 1) (h1 : ∀ j v, d j v = 1) (j : ℕ) (ω : Ω)
    (t : ℝ) (A : Fin 3) : triples (size j) (d j) (G j ω) (X j t ω) A 0 1 = 0 :=
  ((pairwiseClosure_exactness Ω P ν size d G X 1 1 (1 / 2) 0 one_pos one_pos (by norm_num) le_rfl
    hm hd hSIR (Or.inr ⟨1, one_pos, hν⟩)).2.2.2.2.2.2.1 j (fun v => (h1 j v).le) ω t A).1

end Laws

end DomainsTest.Biology.Epidemiology.PairwiseClosureExactness
