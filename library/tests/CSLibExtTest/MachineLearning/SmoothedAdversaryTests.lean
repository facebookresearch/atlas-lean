/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.SmoothedAdversary

/-!
# Smoothed adversary tests

* `IsSmooth μ σ D` is `D ≤ σ⁻¹ • μ`; a smaller `σ` gives a weaker condition, and for `σ = 0` it is
  absolute continuity `D ≪ μ`.
* At `σ = 1`: every measure is `1`-smooth with respect to itself, and a `1`-smooth probability
  measure with respect to a probability measure `μ` is `μ`. So, for a probability measure
  `μ`, a `1`-smooth adaptive adversary draws every instance from `μ`, and the adversary that draws
  every instance from `μ` and labels it by a fixed measurable hypothesis is such an adversary.
* Concentration: for the uniform distribution on `Bool`, the point mass at `true` is
  `1/2`-smooth but not `1`-smooth.
* `historyLaw` is a probability measure when every kernel is a Markov kernel, and the expected
  regret over `0` rounds is `0`.
-/

@[expose] public section

namespace Cslib.MachineLearning.SmoothedAdversaryTests

open Cslib.MachineLearning.SmoothedAdversary Cslib.MachineLearning.OnlineClassification
open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-! ### `IsSmooth` -/

/- `σ`-smoothness is the bound `D ≤ σ⁻¹ • μ` between measures. -/
theorem isSmooth_iff_le_smul (μ D : Measure X) (σ : ℝ≥0∞) :
    IsSmooth μ σ D ↔ D ≤ σ⁻¹ • μ := by
  rw [Measure.le_iff]
  refine forall₂_congr fun E _ ↦ ?_
  rw [smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

/- A smaller `σ` gives a weaker condition. -/
theorem isSmooth_mono {μ D : Measure X} {σ σ' : ℝ≥0∞} (hσ : σ' ≤ σ) (h : IsSmooth μ σ D) :
    IsSmooth μ σ' D :=
  fun E hE ↦ (h E hE).trans (ENNReal.div_le_div_left hσ _)

/- For `σ = 0`, smoothness is absolute continuity. -/
theorem isSmooth_zero_iff (μ D : Measure X) : IsSmooth μ 0 D ↔ D ≪ μ := by
  refine ⟨fun h ↦ Measure.AbsolutelyContinuous.mk fun E hE hμ ↦ ?_, fun h E _ ↦ ?_⟩
  · simpa [hμ] using h E hE
  · by_cases hμ : μ E = 0
    · simp [h hμ]
    · simp [ENNReal.div_zero hμ]

/-! ### The case `σ = 1` -/

/- A measure is `1`-smooth with respect to itself. -/
theorem isSmooth_one_self (μ : Measure X) : IsSmooth μ 1 μ :=
  fun E _ ↦ by rw [div_one]

/- A `1`-smooth probability measure with respect to a probability measure `μ` is `μ`. -/
theorem eq_of_isSmooth_one {μ D : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure D]
    (h : IsSmooth μ 1 D) : D = μ := by
  ext E hE
  refine le_antisymm (by simpa using h E hE) ?_
  have hc := h Eᶜ hE.compl
  rw [div_one, prob_compl_eq_one_sub hE, prob_compl_eq_one_sub hE] at hc
  exact (ENNReal.sub_le_sub_iff_left prob_le_one ENNReal.one_ne_top).1 hc

/- A `1`-smooth adaptive adversary with respect to a probability measure `μ` draws every instance
from `μ`, whatever the earlier examples. -/
theorem fst_eq_of_isSmoothAdversary_one {μ : Measure X} [IsProbabilityMeasure μ]
    {κ : (t : ℕ) → Kernel (Fin t → X × Bool) (X × Bool)} [∀ t, IsMarkovKernel (κ t)]
    (h : IsSmoothAdversary μ 1 κ) (t : ℕ) (s : Fin t → X × Bool) : (κ t s).fst = μ :=
  eq_of_isSmooth_one (h t s)

/- The adversary that draws every instance from `μ` and labels it by a fixed measurable
hypothesis `f` is `1`-smooth with respect to `μ`. -/
theorem isSmoothAdversary_one_const (μ : Measure X) {f : X → Bool} (hf : Measurable f) :
    IsSmoothAdversary μ 1
      (fun t ↦ Kernel.const (Fin t → X × Bool) (μ.map fun x ↦ (x, f x))) := by
  intro t s
  rw [Kernel.const_apply]
  change IsSmooth μ 1 (μ.map fun x ↦ (id x, f x)).fst
  rw [Measure.fst_map_prodMk measurable_id hf, Measure.map_id]
  exact isSmooth_one_self μ

/-! ### Concentration -/

/- For the uniform distribution on `Bool`, the point mass at `true` is `1/2`-smooth. -/
theorem isSmooth_half_dirac_true :
    IsSmooth ((2⁻¹ : ℝ≥0∞) • Measure.count) 2⁻¹ (Measure.dirac true) := by
  intro E hEm
  rw [smul_apply, smul_eq_mul, mul_comm (2⁻¹ : ℝ≥0∞),
    ENNReal.mul_div_cancel_right (by simp) (by simp)]
  by_cases hE : true ∈ E
  · rw [Measure.dirac_apply_of_mem hE, ← Measure.count_singleton true]
    exact measure_mono (Set.singleton_subset_iff.2 hE)
  · simp [Measure.dirac_apply' _ hEm, hE]

/- For the uniform distribution on `Bool`, the point mass at `true` is not `1`-smooth: it puts
mass `1` on `{true}`, which has measure `1/2`. -/
theorem not_isSmooth_one_dirac_true :
    ¬ IsSmooth ((2⁻¹ : ℝ≥0∞) • Measure.count) 1 (Measure.dirac true) := by
  intro h
  have h1 := h {true} (measurableSet_singleton true)
  rw [Measure.dirac_apply_of_mem rfl, div_one, smul_apply, smul_eq_mul,
    Measure.count_singleton, mul_one] at h1
  exact absurd h1 (by norm_num)

/-! ### Law of the examples and expected regret -/

/- The law of the first `n` examples is a probability measure when every kernel is a Markov
kernel. -/
instance isProbabilityMeasure_historyLaw (κ : (t : ℕ) → Kernel (Fin t → X × Bool) (X × Bool))
    [∀ t, IsMarkovKernel (κ t)] (n : ℕ) : IsProbabilityMeasure (historyLaw κ n) := by
  induction n with
  | zero => rw [historyLaw]; infer_instance
  | succ n ih => rw [historyLaw]; infer_instance

/- Over `0` rounds the expected regret is `0`. -/
theorem expectedRegret_zero (A : List (X × Bool) → X → unitInterval) (H : Set (X → Bool))
    (κ : (t : ℕ) → Kernel (Fin t → X × Bool) (X × Bool)) : expectedRegret A H κ 0 = 0 := by
  have h0 : regret A H [] = 0 := by
    simp only [regret, expectedMistakes_nil, mistakes_nil, zero_sub, neg_eq_zero, Nat.cast_eq_zero]
    rcases H.eq_empty_or_nonempty with rfl | ⟨h, hh⟩
    · simp
    · exact Nat.sInf_eq_zero.2 (Or.inl ⟨h, hh, rfl⟩)
  simp [expectedRegret, h0]

end Cslib.MachineLearning.SmoothedAdversaryTests
