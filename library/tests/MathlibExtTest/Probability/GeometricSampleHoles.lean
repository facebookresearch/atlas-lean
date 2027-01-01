/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.GeometricSampleHoles
import Mathlib.Tactic

/-!
# Integer and fractional shifts of geometric tails

For success probability one half, the expected hole count is always one after a positive
number of draws. An algebraic probability realizes a two-step shift, while success probability
one quarter lies strictly between two successive tail powers.
-/

noncomputable section

namespace MathlibExtTest.GeometricSampleHoles

open MeasureTheory ProbabilityTheory ProbabilityTheory.GeometricSample Finset Filter
open scoped unitInterval Topology

private def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (X : ℕ → Ω → ℕ)
    (hi : iIndepFun X μ) (hx : ∀ i, MeasurePreserving (X i) μ (geometricMeasure half)) (n : ℕ) :
    (∫ ω, ((holes (fun j : Fin (n + 1) ↦ X j ω)).card : ℝ) ∂μ) = 1 := by
  have pos : 0 < (half : ℝ) := by norm_num [half]
  have hq : half ≠ 0 := unitInterval.pos_iff_ne_zero.mp pos
  have h := (holeProfile_exact_shift half hq 1 (by norm_num [half])).1 (n + 1)
  rw [integral_card_holes half hq (fun j : Fin (n + 1) ↦ X j.val)
    (hi.precomp Fin.val_injective) (fun j ↦ hx j.val)]; simpa using h

-- A one-draw model on ℕ itself; no independent infinite extension on this space is assumed.
example (q : unitInterval) (hq : q ≠ 0) :
    (∫ k, ((holes (fun _ : Fin 1 ↦ k)).card : ℝ) ∂geometricMeasure q) = holeProfile q 1 :=
  integral_card_holes q hq (fun _ : Fin 1 ↦ id) iIndepFun.of_subsingleton
    (fun _ ↦ MeasurePreserving.id _)

private def golden : unitInterval := ⟨(3 - Real.sqrt 5) / 2, by
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]⟩

example : (∀ n : ℕ, 0 < n → holeProfile golden n = 2 - (golden : ℝ) ^ n) ∧
    Tendsto (holeProfile golden) atTop (𝓝 2) := by
  have S := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have pos : 0 < (golden : ℝ) := by dsimp [golden]; nlinarith [Real.sqrt_nonneg 5]
  have g := holeProfile_exact_shift golden (ne_of_gt (show 0 < golden from pos)) 2
    (by dsimp [golden]; nlinarith)
  refine ⟨fun n hn ↦ ?_, by simpa using g.2⟩
  rw [g.1 n]; simp [sum_range_succ, zero_pow hn.ne']

example (n : ℕ) : let q : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
    holeProfile q n ≤ 4 + 68 / 81 := by
  dsimp only
  let q : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
  have pos : 0 < (q : ℝ) := by norm_num [q]
  have H := holeProfile_interpolated q (ne_of_gt (show 0 < q from pos)) n 4 (68 / 81)
    (by constructor <;> norm_num) (by norm_num [q])
  exact H.2

-- Label zero is occupied here; repeated observations of four do not fill the gaps.
example : holes ![0, 4, 4, 2] = {1, 3} := by decide

-- One draw attains the uniform bound at three quarters, but the mean is not constant.
example : let q : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩
    holeProfile q 1 = 1 / 3 ∧ (∀ n, holeProfile q n ≤ 1 / 3) ∧
      ¬ ∀ n, 0 < n → holeProfile q n = holeProfile q 1 := by
  dsimp only
  let q : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩
  have H := holeProfile_large_success q (by norm_num [q])
  have pos : 0 < (q : ℝ) := by norm_num [q]
  have ne := (holeProfile_constant_iff q (unitInterval.pos_iff_ne_zero.mp pos)).not
  refine ⟨?_, ?_, ne.mpr ?_⟩
  · convert H.2 using 1; norm_num [q]
  · intro n; convert H.1 n using 1; norm_num [q]
  · norm_num [q]

end MathlibExtTest.GeometricSampleHoles
