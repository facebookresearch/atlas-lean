/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GuidedSteps

/-!
# Guiding each step is not guiding the whole answer: tests

* No token: both guided laws are the point mass at the empty answer.
* One token: both guided laws are equal for every strength.
* The example at the strengths `0`, `1` and `2`.
* In the two-token example with a zero-success prefix and positive overall success, the step-by-step
  law of strength `1` is the law given success.
-/

namespace CSLibExtTest.MachineLearning.GuidedStepsTests

open Cslib.MachineLearning.TokenLevelKL Cslib.MachineLearning.GuidedSteps

variable {V : Type} [Fintype V]

/-! ### No token -/

-- With no token, both guided laws give the empty answer the probability `1`.
example (s : ℝ) (π : (t : ℕ) → (Fin t → V) → PMF V) (l : (t : ℕ) → (Fin t → V) → unitInterval) :
    stepLaw s π l 0 = answerLaw s π l 0 := by
  refine PMF.ext fun x => ?_
  have h1 : ∀ μ : PMF (Fin 0 → V), μ x = 1 := fun μ => by
    have h := μ.tsum_coe
    rw [tsum_fintype, Fintype.sum_unique] at h
    rwa [Subsingleton.elim x default]
  rw [h1, h1]

/-! ### One token -/

-- With one token, the step-by-step and the whole-answer guided laws are equal for every strength.
example (s : ℝ) (π : (t : ℕ) → (Fin t → V) → PMF V) (l : (t : ℕ) → (Fin t → V) → unitInterval) :
    stepLaw s π l 1 = answerLaw s π l 1 := by
  have hsnoc : ∀ a : V, Fin.snoc (α := fun _ => V) (fun i : Fin 0 => i.elim0) a = fun _ => a :=
    fun a => funext fun i => by fin_cases i; rfl
  have hx : ∀ x : Fin 1 → V, x = fun _ => x 0 := fun x => funext fun i => by fin_cases i; rfl
  have htake : ∀ x : Fin 1 → V, Fin.take 0 (Nat.zero_le 1) x = fun i => i.elim0 :=
    fun x => funext fun i => i.elim0
  have hp : ∀ x : Fin 1 → V, seqLaw π 1 x = π 0 (fun i => i.elim0) (x 0) := fun x => by
    rw [seqLaw_apply, Fin.prod_univ_one]
    change π 0 (Fin.take 0 (Nat.zero_le 1) x) (x 0) = _
    rw [htake x]
  have hq : ∀ x : Fin 1 → V, stepLaw s π l 1 x =
      guide s (π 0 fun i => i.elim0) (fun a => l 1 fun _ => a) (x 0) := fun x => by
    rw [stepLaw, seqLaw_apply, Fin.prod_univ_one]
    change guide s (π 0 (Fin.take 0 (Nat.zero_le 1) x)) (fun a => l 1 (Fin.snoc (α := fun _ => V)
      (Fin.take 0 (Nat.zero_le 1) x) a)) (x 0) = _
    rw [htake x]
    simp only [hsnoc]
  have hN : ∑ b, (seqLaw π 1 b).toReal * (l 1 b : ℝ) ^ s =
      ∑ a, (π 0 (fun i => i.elim0) a).toReal * (l 1 fun _ => a : ℝ) ^ s := by
    rw [← (Equiv.funUnique (Fin 1) V).symm.sum_comp]
    exact Finset.sum_congr rfl fun a _ => by rw [hp]; rfl
  refine PMF.ext fun x => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), hq,
    answerLaw, guide_toReal, guide_toReal, hN, hp, ← hx x]

/-! ### The example -/

-- At strength `0` both successes are `11/20`, that of the model.
example : ∑ x, (stepLaw 0 examplePolicy exampleSuccess 2 x).toReal * exampleSuccess 2 x =
      11 / 20 ∧
    ∑ x, (answerLaw 0 examplePolicy exampleSuccess 2 x).toReal * exampleSuccess 2 x = 11 / 20 := by
  obtain ⟨h0, h1, -⟩ := guided_laws examplePolicy exampleSuccess 2
  have hm := (stepLaw_success_ge examplePolicy exampleSuccess 2 success_example.1).1
  rw [h0, h1, hm]
  exact ⟨rfl, rfl⟩

-- At strength `1` both successes are `43/55`.
example : ∑ x, (stepLaw 1 examplePolicy exampleSuccess 2 x).toReal * exampleSuccess 2 x =
      43 / 55 ∧
    ∑ x, (answerLaw 1 examplePolicy exampleSuccess 2 x).toReal * exampleSuccess 2 x = 43 / 55 := by
  obtain ⟨h1, h2⟩ := success_example.2.1 1 one_pos
  rw [h1, h2]
  norm_num

-- At strength `2` the step-by-step success `233/305` is smaller and the whole-answer success
-- `179/215` larger than `43/55`.
example : ∑ x, (stepLaw 2 examplePolicy exampleSuccess 2 x).toReal * exampleSuccess 2 x =
      233 / 305 ∧
    ∑ x, (answerLaw 2 examplePolicy exampleSuccess 2 x).toReal * exampleSuccess 2 x =
      179 / 215 ∧ (233 / 305 : ℝ) < 43 / 55 ∧ (43 / 55 : ℝ) < 179 / 215 := by
  obtain ⟨h1, h2⟩ := success_example.2.1 2 two_pos
  rw [h1, h2, show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast,
    show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  norm_num

/-! ### A prefix of success `0` -/

-- Two tokens, uniform next tokens, and success `1` exactly when the first token is `1`.
noncomputable def zeroPrefix : (t : ℕ) → (Fin t → Fin 2) → unitInterval
  | 0, _ => ⟨1 / 2, by norm_num, by norm_num⟩
  | _ + 1, h => if h 0 = 0 then 0 else 1

-- The success model is consistent, and the step-by-step law of strength `1` gives the answers
-- that begin with `1` the probability `1/2` and the others `0`, even though the next-token law
-- after the prefix `0` is kept.
example : (∀ x : Fin 2 → Fin 2, (stepLaw 1 examplePolicy zeroPrefix 2 x).toReal =
      if x 0 = 0 then 0 else 1 / 2) ∧
    (1 / 2 : ℝ) ≤ ∑ x, (stepLaw 3 examplePolicy zeroPrefix 2 x).toReal * zeroPrefix 2 x := by
  have hπ : ∀ t (h : Fin t → Fin 2) a, (examplePolicy t h a).toReal = 1 / 2 := fun t h a => by
    simp only [examplePolicy, PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv]
    norm_num
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hcons : ∀ t < 2, ∀ h : Fin t → Fin 2, (zeroPrefix t h : ℝ) =
      ∑ a, (examplePolicy t h a).toReal *
        zeroPrefix (t + 1) (Fin.snoc (α := fun _ => Fin 2) h a) := by
    intro t ht h
    interval_cases t
    · simp only [hπ, Fin.sum_univ_two, zeroPrefix]
      simp [Fin.snoc, h10]
    · simp only [hπ, Fin.sum_univ_two, zeroPrefix]
      by_cases h0 : h 0 = 0
      · simp [Fin.snoc, h0]
      · simp [Fin.snoc, h0]
        norm_num
  have hp : ∀ x : Fin 2 → Fin 2, (seqLaw examplePolicy 2 x).toReal = 1 / 4 := fun x => by
    rw [seqLaw_apply, ENNReal.toReal_prod, Fin.prod_univ_two, hπ, hπ]
    norm_num
  obtain ⟨-, -, h1⟩ := guided_laws examplePolicy zeroPrefix 2
  have h0 : (0 : ℝ) < zeroPrefix 0 fun i => i.elim0 := by simp [zeroPrefix]
  refine ⟨fun x => ?_, ?_⟩
  · rw [(h1 hcons h0).1 x, hp]
    by_cases hx : x 0 = 0 <;> simp [zeroPrefix, hx]
    norm_num
  · have h := (stepLaw_success_ge examplePolicy zeroPrefix 2 hcons).2 3 (by norm_num)
    simpa [zeroPrefix] using h

end CSLibExtTest.MachineLearning.GuidedStepsTests
