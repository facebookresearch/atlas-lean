/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.TruncatedSampling
import Mathlib.Tactic

/-!
# Tests for training on truncated samples

* `softmax_three`: a softmax over three tokens with the weights `e^t, 1, 1`, the allowed set of
  the first two tokens and the rewards `1, 0, 0`, at `t = 0`. The truncated policy is `(1/2, 1/2)`,
  its value `1/2`; the score expectation with the baseline `0` is `1/3`, the derivative of the
  logarithm of the kept mass is `1/6`, and the derivative of the value is
  `1/3 - (1/2)(1/6) = 1/4`.
* `example_hypotheses`, `example_errors`: the example of the third theorem satisfies the
  hypotheses of the second one at `t = 0`; since its value does not depend on `t`, the second
  theorem gives the error `1/4` of the constant baseline `1/2` and the score expectation `0` with
  the values of the prefixes as baseline.
-/

open Finset Cslib.MachineLearning.VerifiableRewards.TruncatedSampling

namespace CSLibExtTest.MachineLearning.VerifiableRewards.TruncatedSampling

/-! ### One choice: a softmax over three tokens -/

-- The softmax with the weights `e^t, 1, 1`.
noncomputable def softmax (t : ℝ) (y : Fin 3) : ℝ :=
  (if y = 0 then Real.exp t else 1) / (Real.exp t + 2)

-- Its derivatives at `t = 0`.
noncomputable def softmax' (y : Fin 3) : ℝ := if y = 0 then 2 / 9 else -1 / 9

theorem hasDerivAt_softmax (y : Fin 3) :
    HasDerivAt (fun t => softmax t y) (softmax' y) 0 := by
  have hd : HasDerivAt (fun t => Real.exp t + 2) (Real.exp 0) 0 :=
    (Real.hasDerivAt_exp 0).add_const 2
  have hne : Real.exp 0 + 2 ≠ 0 := by positivity
  by_cases hy : y = 0
  · subst hy
    have h := (Real.hasDerivAt_exp 0).div hd hne
    simp only [softmax, softmax', ite_true]
    convert h using 1
    simp only [Real.exp_zero]
    norm_num
  · have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hd hne
    simp only [softmax, softmax', hy, ite_false]
    convert h using 1
    simp only [Real.exp_zero]
    norm_num

-- The allowed tokens and the rewards.
def allowed : Finset (Fin 3) := {0, 1}

noncomputable def reward (y : Fin 3) : ℝ := if y = 0 then 1 else 0

theorem softmax_three :
    truncValue softmax allowed reward 0 = 1 / 2 ∧
      ∑ y ∈ allowed, softmax 0 y / (∑ z ∈ allowed, softmax 0 z) * (reward y - 0) *
        (softmax' y / softmax 0 y) = 1 / 3 ∧
      (∑ y ∈ allowed, softmax' y) / ∑ y ∈ allowed, softmax 0 y = 1 / 6 ∧
      HasDerivAt (truncValue softmax allowed reward) (1 / 4) 0 := by
  have hv : truncValue softmax allowed reward 0 = 1 / 2 := by
    simp [truncValue, allowed, softmax, reward]
    norm_num
  have h1 : ∑ y ∈ allowed, softmax 0 y / (∑ z ∈ allowed, softmax 0 z) * (reward y - 0) *
      (softmax' y / softmax 0 y) = 1 / 3 := by
    simp [allowed, softmax, softmax', reward]
    norm_num
  have h2 : (∑ y ∈ allowed, softmax' y) / ∑ y ∈ allowed, softmax 0 y = 1 / 6 := by
    simp [allowed, softmax, softmax']
    norm_num
  refine ⟨hv, h1, h2, ?_⟩
  have h := (truncated_score softmax softmax' allowed reward (fun y _ => hasDerivAt_softmax y)
    (fun y _ => by simp only [softmax]; positivity) 0).1
  rw [h1, h2, hv] at h
  convert h using 1
  norm_num

/-! ### Answers of two tokens: the example of the third theorem -/

theorem example_hypotheses :
    (∀ x, ∀ v ∈ exampleS x, 0 < exampleP 0 x v) ∧ ∀ x, (exampleS x).Nonempty := by
  refine ⟨fun x v hv => ?_, fun x => ?_⟩
  · by_cases hx : x = [false]
    · subst hx
      simp only [exampleS, ite_true, mem_singleton] at hv
      subst hv
      simp [exampleP]
    · simp [exampleP, hx]
  · by_cases hx : x = [false]
    · simp [exampleS, hx]
    · simp [exampleS, hx]

theorem example_errors :
    expect exampleP exampleS 0 2 [] (scoreSum (fun _ => 0)
        (fun y => 1 / 2 -
          prefixValue exampleP exampleS exampleR 0 (2 + ([] : List Bool).length - y.length) y)
        (fun y _ => (∑ v ∈ exampleS y, exampleP' y v) / normalizer exampleP exampleS 0 y) []) =
      1 / 4 ∧
    expect exampleP exampleS 0 2 [] (scoreSum exampleR
        (fun y =>
          prefixValue exampleP exampleS exampleR 0 (2 + ([] : List Bool).length - y.length) y)
        (fun y v => exampleP' y v / exampleP 0 y v) []) = 0 := by
  obtain ⟨hp, hJ, hL, -⟩ := truncated_constant_baseline
  obtain ⟨hpos, hS⟩ := example_hypotheses
  obtain ⟨h1, h2⟩ := truncated_answers exampleP exampleP' exampleS exampleR hp hpos hS 2 []
  -- the value does not depend on the parameter
  have hconst : HasDerivAt (fun t => prefixValue exampleP exampleS exampleR t 2 []) 0 0 := by
    rw [funext hJ]
    exact hasDerivAt_const 0 _
  have e1 := (h1 fun _ => 1 / 2).unique hconst
  rw [hL] at e1
  exact ⟨by linarith, h2.unique hconst⟩

end CSLibExtTest.MachineLearning.VerifiableRewards.TruncatedSampling
