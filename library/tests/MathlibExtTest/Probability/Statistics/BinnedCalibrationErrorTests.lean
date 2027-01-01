/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.BinnedCalibrationError

/-!
# Tests for the calibration error measured with bins

With one bin the binned error of $z$ is $|\sum_i z_i|/n$, and with every answer in its own bin it is
the mean of $|z_i|$. Merging two bins of $(1, -1)$ lowers the binned error from $1$ to $0$. Two
forecasts $1/2$ followed by two right answers have the calibration error $1/2$. When every
probability is $0$ or $1$ the mean measured error equals the true error. For at least one answer,
independent outcomes and all confidences and success probabilities equal to $1/2$, the mean measured
error is $1/2$ with one answer per bin, $1/4$ with two bins of two answers, and $63/512$ with one
bin of ten answers. With no answer everything is $0$.
-/

@[expose] public section

namespace MathlibExtTest.Probability.Statistics.BinnedCalibrationError

open Finset MeasureTheory MathlibExt.Probability.Statistics.BinnedCalibrationError
open MathlibExt.Probability.Statistics

/-- With one bin the binned error is the absolute value of the sum over the number of answers. -/
example (z : Fin 3 → ℝ) : binnedError (fun _ => ()) z = |∑ i, z i| / 3 := by
  simp [binnedError, image_const univ_nonempty]

/-- With every answer in its own bin the binned error is the mean of the absolute values. -/
example (z : Fin 3 → ℝ) : binnedError id z = (∑ i, |z i|) / 3 := by
  simp [binnedError, filter_eq']

/-- Merging the two bins of $(1, -1)$ lowers the binned error from $1$ to $0$. -/
example : binnedError (fun _ : Fin 2 => ()) ![1, -1] = 0 ∧ binnedError id ![(1 : ℝ), -1] = 1 ∧
    binnedError ((fun _ => ()) ∘ id) ![(1 : ℝ), -1] ≤ binnedError id ![(1 : ℝ), -1] := by
  refine ⟨?_, ?_, binnedError_comp_le id (fun _ => ()) _⟩
  · simp [binnedError, Fin.sum_univ_two]
  · simp [binnedError, filter_eq', Fin.sum_univ_two]

/-- Two forecasts $1/2$ followed by two right answers have the calibration error $1/2$. -/
example : MathlibExt.GameTheory.DeterministicCalibration.l1CalibrationError
    (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ => true) = 1 / 2 := by
  rw [← binnedError_eq_l1CalibrationError]
  simp only [binnedError]
  rw [image_const univ_nonempty]
  simp
  norm_num

/-- When every probability is $0$ or $1$, the mean measured error equals the true error. -/
example {I β : Type*} [Fintype I] [DecidableEq I] [DecidableEq β] (b : I → β) (c q : I → ℝ)
    (hq : ∀ i, q i = 0 ∨ q i = 1) :
    ∫ y, binnedError b (fun i => c i - if y i then 1 else 0)
      ∂(Measurement.localIndepPMF q (fun i => by rcases hq i with h | h <;> simp [h])
        (fun i => by rcases hq i with h | h <;> simp [h])).toMeasure =
      binnedError b (fun i => c i - q i) := by
  have h := integral_binnedError_bounds b c q
    (fun i => by rcases hq i with h | h <;> simp [h])
    (fun i => by rcases hq i with h | h <;> simp [h])
  have h0 : ∀ i, q i * (1 - q i) = 0 := fun i => by rcases hq i with h | h <;> simp [h]
  simp only [h0, sum_const_zero, Real.sqrt_zero, zero_div, add_zero] at h
  exact le_antisymm h.2.1 h.1

/-- With at least one answer, one answer per occupied bin and all confidences equal to $1/2$, the
mean measured error is $1/2$. -/
example : ∫ y, binnedError (id : Fin 3 → Fin 3) (fun i => 1 / 2 - if y i then 1 else 0)
    ∂(Measurement.localIndepPMF (fun _ => 1 / 2) (fun _ => by norm_num)
      (fun _ => by norm_num)).toMeasure = 1 / 2 := by
  rw [(integral_binnedError_half id).2 1 ⟨0⟩ fun i => by simp [filter_eq']]
  norm_num

/-- With two bins of two independent answers each and all confidences and success probabilities
equal to $1/2$, the mean measured error is $1/4$. -/
example : ∫ y, binnedError (fun i : Fin 4 => (i : ℕ) / 2) (fun i => 1 / 2 - if y i then 1 else 0)
    ∂(Measurement.localIndepPMF (fun _ => 1 / 2) (fun _ => by norm_num)
      (fun _ => by norm_num)).toMeasure = 1 / 4 := by
  rw [(integral_binnedError_half _).2 2 ⟨0⟩ (by decide)]
  norm_num

/-- With one bin of ten independent answers and all confidences and success probabilities equal to
$1/2$, the mean measured error is $63/512$. -/
example : ∫ y, binnedError (fun _ : Fin 10 => ()) (fun i => 1 / 2 - if y i then 1 else 0)
    ∂(Measurement.localIndepPMF (fun _ => 1 / 2) (fun _ => by norm_num)
      (fun _ => by norm_num)).toMeasure = 63 / 512 := by
  rw [(integral_binnedError_half _).2 10 ⟨0⟩ fun i => by simp]
  norm_num [Nat.choose]

/-- A perfectly calibrated model with one answer of probability $1/2$ shows a positive mean
measured error. -/
example : 0 < ∫ y, binnedError (fun _ : Fin 1 => ()) (fun i => 1 / 2 - if y i then 1 else 0)
    ∂(Measurement.localIndepPMF (fun _ => 1 / 2) (fun _ => by norm_num)
      (fun _ => by norm_num)).toMeasure :=
  (integral_binnedError_calibrated _ (fun _ => 1 / 2) (fun _ => by norm_num)
    (fun _ => by norm_num)).2.2 ⟨0, by norm_num, by norm_num⟩

/-- For four independent answers of success probability $1/2$ in two bins of two, the mean measured
error exceeds the true error by at most $\sqrt{2/4}/2$. -/
example : (∑ k ∈ univ.image (fun i : Fin 4 => (i : ℕ) / 2),
      √(∑ _i ∈ (univ : Finset (Fin 4)).filter (fun i : Fin 4 => (i : ℕ) / 2 = k),
        (1 / 2 : ℝ) * (1 - 1 / 2))) / 4 ≤ √(2 / 4) / 2 := by
  have h := (integral_binnedError_bounds (fun i : Fin 4 => (i : ℕ) / 2) (fun _ => 1 / 2)
    (fun _ => 1 / 2) (fun _ => by norm_num) (fun _ => by norm_num)).2.2
  have hB : #(univ.image (fun i : Fin 4 => (i : ℕ) / 2)) = 2 := by decide
  simpa [hB] using h

/-- With no answer the binned error is $0$. -/
example (z : Fin 0 → ℝ) (b : Fin 0 → Unit) : binnedError b z = 0 := by
  simp [binnedError]

end MathlibExtTest.Probability.Statistics.BinnedCalibrationError
