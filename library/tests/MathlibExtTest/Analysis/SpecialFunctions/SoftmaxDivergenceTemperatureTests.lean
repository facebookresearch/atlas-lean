/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.SoftmaxDivergenceTemperature

/-! Tests for the divergence between two softmaxes at high and low temperature, with three answers,
the logits `z = (2, 0, 0)` of the first vector and `v = (0, 0, 1)` of the second: at high
temperature `T²` times the divergence tends to `7/9`, half the variance of `(2, 0, -1)`; at low
temperature `T` times the divergence tends to `1 - 0 = 1`; and logits that differ by the constant
`3` have divergence `0` at the temperature `-2`. The cases of one answer and of no answer, and a
limit `0` at low temperature, are tested too. -/

@[expose] public section

open Real Filter Topology Finset MathlibExt.Probability.FiniteProbability

namespace MathlibExtTest.Analysis.SpecialFunctions.SoftmaxDivergenceTemperature

/-- The logits `(2, 0, 0)`. -/
def zLogits : Fin 3 → ℝ := ![2, 0, 0]

/-- The logits `(0, 0, 1)`. -/
def vLogits : Fin 3 → ℝ := ![0, 0, 1]

-- The first answer is the only best answer of `zLogits`.
private theorem zLogits_lt : ∀ y, y ≠ 0 → zLogits y < zLogits 0 := by
  intro y hy
  fin_cases y
  · exact absurd rfl hy
  · norm_num [zLogits]
  · norm_num [zLogits]

-- At high temperature, `T²` times the divergence tends to `7/9`.
example : Tendsto (fun T ↦ T ^ 2 * softmaxDivergence zLogits vLogits T) atTop (𝓝 (7 / 9)) := by
  have h := (tendsto_sq_mul_softmaxDivergence_atTop zLogits vLogits).1
  have hvar : sampleVar (fun i ↦ zLogits i - vLogits i) / 2 = 7 / 9 := by
    simp only [sampleVar, sampleMean_eq_sum_div, Fintype.card_fin, Fin.sum_univ_three, zLogits,
      vLogits]
    norm_num
  rwa [hvar] at h

-- At low temperature, `T` times the divergence tends to `1`.
example : Tendsto (fun T ↦ T * softmaxDivergence zLogits vLogits T) (𝓝[>] 0) (𝓝 1) := by
  have h := (tendsto_mul_softmaxDivergence_nhdsGT_zero zLogits vLogits 0 zLogits_lt).1
  have hmax : univ.sup' ⟨0, mem_univ 0⟩ vLogits - vLogits 0 = 1 := by
    have : univ.sup' ⟨0, mem_univ 0⟩ vLogits = 1 := by
      refine le_antisymm (Finset.sup'_le _ _ fun y _ ↦ ?_) ?_
      · fin_cases y <;> norm_num [vLogits]
      · exact Finset.le_sup'_of_le vLogits (mem_univ 2) (by norm_num [vLogits])
    rw [this]
    norm_num [vLogits]
  rwa [hmax] at h

-- The logits `(1, 0, 1)` have the best answer of the first vector among their best answers: at low
-- temperature the limit is `0`.
example : Tendsto (fun T ↦ T * softmaxDivergence zLogits ![1, 0, 1] T) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_mul_softmaxDivergence_nhdsGT_zero zLogits ![1, 0, 1] 0 zLogits_lt
  rw [h.2.2 fun y ↦ by fin_cases y <;> norm_num] at h
  exact h.1

-- One answer only: at low temperature the limit is `0`.
example (z v : Unit → ℝ) : Tendsto (fun T ↦ T * softmaxDivergence z v T) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_mul_softmaxDivergence_nhdsGT_zero z v () fun y hy ↦ absurd rfl hy
  rw [h.2.2 fun y ↦ le_rfl] at h
  exact h.1

-- No answer: the high-temperature limit is `0`, and the divergence is `0`.
example (z v : Fin 0 → ℝ) :
    Tendsto (fun T ↦ T ^ 2 * softmaxDivergence z v T) atTop (𝓝 0) ∧
      softmaxDivergence z v 1 = 0 := by
  have h := tendsto_sq_mul_softmaxDivergence_atTop z v
  rw [h.2.2 ⟨0, fun i ↦ i.elim0⟩, zero_div] at h
  exact ⟨h.1, (softmaxDivergence_eq_zero_iff z v one_ne_zero).2.2 ⟨0, fun i ↦ i.elim0⟩⟩

-- Logits that differ by `3` have divergence `0`, also at the temperature `-2`.
example : softmaxDivergence zLogits (fun i ↦ zLogits i - 3) (-2) = 0 :=
  (softmaxDivergence_eq_zero_iff zLogits _ (by norm_num)).2.2 ⟨3, fun i ↦ by ring⟩

-- The logits `(2, 0, 0)` and `(0, 0, 1)` have a positive divergence at the temperature `-2`.
example : 0 < softmaxDivergence zLogits vLogits (-2) := by
  have h := softmaxDivergence_eq_zero_iff zLogits vLogits (T := -2) (by norm_num)
  refine lt_of_le_of_ne h.1 fun h0 ↦ ?_
  obtain ⟨c, hc⟩ := h.2.1 h0.symm
  have h1 := hc 0
  have h2 := hc 1
  norm_num [zLogits, vLogits] at h1 h2
  linarith

end MathlibExtTest.Analysis.SpecialFunctions.SoftmaxDivergenceTemperature
