/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.SigmaFinitePoissonPointProcess
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Tests for Poisson point processes with σ-finite intensity

The definition can be satisfied: with zero intensity, the process of zero measures is a Poisson
point process. The count process of a set of finite intensity is recovered as a Poisson process.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.Process.SigmaFinitePoissonPointProcess

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} {mS : MeasurableSpace S}

/-- Constant random variables are independent under a probability measure. -/
private theorem iIndepFun_const {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (P : Measure Ω) [IsProbabilityMeasure P] (c : ∀ i, β i) :
    iIndepFun (fun i (_ : Ω) ↦ c i) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets _
  by_cases h : ∀ i ∈ s, c i ∈ sets i
  · have h1 : (⋂ i ∈ s, (fun _ : Ω ↦ c i) ⁻¹' sets i) = Set.univ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
      exact h
    rw [h1, measure_univ]
    symm
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have : (fun _ : Ω ↦ c i) ⁻¹' sets i = Set.univ := by
      ext ω
      simp [h i hi]
    rw [this, measure_univ]
  · push Not at h
    obtain ⟨j, hj, hcj⟩ := h
    have h0 : (fun _ : Ω ↦ c j) ⁻¹' sets j = ∅ := by
      ext ω
      simp [hcj]
    have h1 : (⋂ i ∈ s, (fun _ : Ω ↦ c i) ⁻¹' sets i) = ∅ := by
      refine Set.eq_empty_of_subset_empty fun ω hω ↦ ?_
      simp only [Set.mem_iInter, Set.mem_preimage] at hω
      exact hcj (hω j hj)
    rw [h1, measure_empty]
    symm
    exact Finset.prod_eq_zero hj (by rw [h0, measure_empty])

/-- The Poisson law of mean `0` is the point mass at `0`. -/
private theorem poissonMeasure_zero : poissonMeasure 0 = Measure.dirac 0 := by
  refine Measure.ext_of_singleton fun n ↦ ?_
  rw [poissonMeasure_singleton]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Measure.dirac_apply' _ (measurableSet_singleton n)]
    have hne : (0 : ℕ) ∉ ({n} : Set ℕ) := by
      simpa using hn.ne
    simp [hne, zero_pow hn.ne']

/-- The zero process is a Poisson process of rate `0`. -/
private theorem isPoissonProcess_zero (P : Measure Ω) [IsProbabilityMeasure P] :
    IsPoissonProcess (fun _ _ ↦ 0) 0 P where
  ae_zero := Filter.Eventually.of_forall fun _ ↦ rfl
  ae_monotone := Filter.Eventually.of_forall fun _ ↦ monotone_const
  hasIndepIncrements := fun n _ _ ↦ by
    simpa using iIndepFun_const P (fun _ : Fin n ↦ (0 : ℕ))
  hasLaw_sub := fun _ _ _ ↦
    ⟨aemeasurable_const, by
      rw [zero_mul, Measure.map_const, measure_univ, one_smul, poissonMeasure_zero]⟩

/-- The definition can be satisfied: with zero intensity, the zero process is a Poisson point
process. -/
example (P : Measure Ω) [IsProbabilityMeasure P] :
    IsPoissonPointProcess (fun _ _ ↦ (0 : Measure S)) 0 P where
  measurable _ _ _ := measurable_const
  counting _ _ := ⟨Empty, inferInstance, Empty.elim, (Measure.sum_of_isEmpty _).symm⟩
  indep n _ _ _ := by
    simpa using iIndepFun_const P (fun (_ : Fin n) (_ : ℝ≥0) ↦ (0 : ℝ≥0∞))
  poisson _ _ _ := ⟨fun _ _ ↦ 0, fun _ _ ↦ by simp, by simpa using isPoissonProcess_zero P⟩

/-- The count process of a set of finite intensity is a Poisson process of rate `ν B`. -/
example {N : ℝ≥0 → Ω → Measure S} {ν : Measure S} [SigmaFinite ν] {P : Measure Ω}
    [IsProbabilityMeasure P] (hN : IsPoissonPointProcess N ν P) {B : Set S}
    (hB : MeasurableSet B) (hνB : ν B < ∞) :
    ∃ M : ℝ≥0 → Ω → ℕ, (∀ t ω, N t ω B = M t ω) ∧ IsPoissonProcess M (ν B).toNNReal P :=
  hN.poisson B hB hνB

end MathlibExtTest.Probability.Process.SigmaFinitePoissonPointProcess
