/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.VonBahrEsseen

/-!
# Tests for the von Bahr–Esseen inequality for symmetric summands

* With a common bound `M` on the `p`-th absolute moments, the tail of the sum of `n` summands is
  at most `n M / t^p`.
* For `p = 1` the moment inequality is `E|∑ i, X i| ≤ ∑ i, E|X i|`.
* For `p = 3/2` and `n` summands with `E|X i|^(3/2) ≤ M`, the tail of the sum at `n ε` is at most
  `n M / (n ε)^(3/2)`, that is `M / (√n ε^(3/2))`, which tends to `0` without a variance.
-/

namespace MathlibExtTest.Probability.VonBahrEsseen

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

-- Test section: a common moment bound gives the tail bound `n M / t^p`.
example {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hsymm : ∀ i, (μ.map (X i)).map (fun x ↦ -x) = μ.map (X i)) {p M : ℝ} (hp0 : 0 < p)
    (hp2 : p ≤ 2) (hint : ∀ i, Integrable (fun ω ↦ |X i ω| ^ p) μ)
    (hM : ∀ i, ∫ ω, |X i ω| ^ p ∂μ ≤ M) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ |∑ i, X i ω|} ≤ n * M / t ^ p := by
  obtain ⟨-, -, htail⟩ := integral_abs_sum_rpow_le_of_symmetric hX hind hsymm hp0 hp2 hint
  refine (htail t ht).trans ?_
  gcongr
  calc ∑ i, ∫ ω, |X i ω| ^ p ∂μ ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ ↦ hM i
    _ = n * M := by simp

-- Test section: the case `p = 1`.
example {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hsymm : ∀ i, (μ.map (X i)).map (fun x ↦ -x) = μ.map (X i))
    (hint : ∀ i, Integrable (X i) μ) :
    ∫ ω, |∑ i, X i ω| ∂μ ≤ ∑ i, ∫ ω, |X i ω| ∂μ := by
  have h := (integral_abs_sum_rpow_le_of_symmetric hX hind hsymm one_pos one_le_two
    (fun i ↦ by simpa only [Real.rpow_one] using (hint i).abs)).2.1
  simpa only [Real.rpow_one] using h

-- Test section: `p = 3/2`, a tail bound for the sum of `n` summands at `n ε`.
example {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hsymm : ∀ i, (μ.map (X i)).map (fun x ↦ -x) = μ.map (X i))
    (hint : ∀ i, Integrable (fun ω ↦ |X i ω| ^ (3 / 2 : ℝ)) μ) {M : ℝ}
    (hM : ∀ i, ∫ ω, |X i ω| ^ (3 / 2 : ℝ) ∂μ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | n * ε ≤ |∑ i, X i ω|} ≤ n * M / ((n : ℝ) * ε) ^ (3 / 2 : ℝ) := by
  obtain ⟨-, -, htail⟩ := integral_abs_sum_rpow_le_of_symmetric hX hind hsymm
    (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num) hint
  have hpos : (0 : ℝ) < n * ε := mul_pos (by exact_mod_cast hn) hε
  refine (htail _ hpos).trans ?_
  gcongr
  calc ∑ i, ∫ ω, |X i ω| ^ (3 / 2 : ℝ) ∂μ ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ ↦ hM i
    _ = n * M := by simp

end MathlibExtTest.Probability.VonBahrEsseen
