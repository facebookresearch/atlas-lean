/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.MaskedDecoding

/-!
# Tests for masked decoding

Two tokens `0` and `1`, answers of two tokens. The first token is `0` or `1` with probability
$1/2$ each; after `0`, the second token is `0` with probability $1/10$ and `1` with probability
$9/10$; after `1`, each with probability $1/2$. The allowed answers are all but `(0, 1)`: after
the first token `0`, only one continuation in ten is allowed.

* The constraint has probability $\pi(C) = 11/20$.
* The masked law gives $1/2$ to each first token, while the conditional law gives $1/11$ to the
  first token `0` and $10/11$ to the first token `1`; so the two laws differ.
* The normalizers are $1/10$ on the answer `(0, 0)` and $1$ on the answers that start with `1`:
  they are not constant on the allowed answers.
-/

open Finset Cslib.MachineLearning.MaskedDecoding

namespace CSLibExtTest.MachineLearning.MaskedDecoding

/-- The next-token weights of the example. -/
noncomputable def q (u : List (Fin 2)) (a : Fin 2) : ℝ :=
  if u = [0] then ![1 / 10, 9 / 10] a else 1 / 2

/-- The allowed answers: all but `(0, 1)`. -/
def allowed : Set (Fin 2 → Fin 2) := {y | ¬ (y 0 = 0 ∧ y 1 = 1)}

/-- The weights are nonnegative. -/
theorem q_nonneg (u : List (Fin 2)) (a : Fin 2) : 0 ≤ q u a := by
  unfold q
  split_ifs
  · fin_cases a <;> norm_num
  · norm_num

-- A sum over the answers of two tokens, written out.
private lemma sum_two (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ y, f y = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  have e : ∀ a b : Fin 2, (piFinTwoEquiv fun _ => Fin 2).symm (a, b) = ![a, b] := fun a b => by
    ext i
    fin_cases i <;> rfl
  simp only [e]
  ring

-- A sum over the answers of one token, written out.
private lemma sum_one (f : (Fin 1 → Fin 2) → ℝ) : ∑ w, f w = f ![0] + f ![1] := by
  rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
  congr 2 <;> ext i <;> fin_cases i <;> rfl

/-- **The probability of the constraint** is $11/20$. -/
theorem mass_allowed : mass 2 q allowed = 11 / 20 := by
  rw [mass, sum_two]
  simp [allowed, prob, q]
  norm_num

-- The first-step masses of the two first tokens.
private lemma mass_after (b : Fin 2) :
    mass 1 (fun u => q (b :: u)) {w | (Fin.cons b w : Fin 2 → Fin 2) ∈ allowed} =
      if b = 0 then 1 / 10 else 1 := by
  rw [mass, sum_one]
  fin_cases b <;> norm_num [allowed, prob, q]

private lemma live_iff (b : Fin 2) : live 1 q allowed b := by
  rw [live, mass_after]
  fin_cases b <;> norm_num [q]

private lemma liveMass_root : liveMass 1 q allowed = 1 := by
  rw [liveMass, Fin.sum_univ_two]
  simp only [live_iff, ↓reduceIte, q]
  norm_num

/-- **The masked law gives each first token the probability $1/2$.** -/
theorem masked_values :
    masked 2 q allowed ![0, 0] = 1 / 2 ∧ masked 2 q allowed ![0, 1] = 0 ∧
      masked 2 q allowed ![1, 0] = 1 / 4 ∧ masked 2 q allowed ![1, 1] = 1 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [masked, live_iff, liveMass_root, ↓reduceIte, Matrix.cons_val_zero]
    norm_num [live, liveMass, mass, prob, q, allowed, Fin.sum_univ_two]

/-- **The conditional law gives the first token `0` the probability $1/11$.** -/
theorem cond_values :
    conditioned 2 q allowed ![0, 0] = 1 / 11 ∧ conditioned 2 q allowed ![0, 1] = 0 ∧
      conditioned 2 q allowed ![1, 0] = 5 / 11 ∧ conditioned 2 q allowed ![1, 1] = 5 / 11 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [conditioned, mass_allowed]
    norm_num [allowed, prob, q]

/-- **Masking is not conditioning here.** The masked law gives probability $1/2$ to the answers
that start with `0`, the conditional law $1/11$; the normalizer is $1/10$ on `(0, 0)` and $1$ on
`(1, 0)`. -/
theorem masked_ne_cond :
    masked 2 q allowed ![0, 0] + masked 2 q allowed ![0, 1] = 1 / 2 ∧
      conditioned 2 q allowed ![0, 0] + conditioned 2 q allowed ![0, 1] = 1 / 11 ∧
      masked 2 q allowed ≠ conditioned 2 q allowed ∧
      normalizer 2 q allowed ![0, 0] = 1 / 10 ∧ normalizer 2 q allowed ![1, 0] = 1 := by
  obtain ⟨m1, m2, -, -⟩ := masked_values
  obtain ⟨c1, c2, -, -⟩ := cond_values
  refine ⟨by rw [m1, m2]; norm_num, by rw [c1, c2]; norm_num, fun h => ?_, ?_, ?_⟩
  · have := congrFun h ![0, 0]
    rw [m1, c1] at this
    norm_num at this
  · simp only [normalizer, liveMass_root, Matrix.cons_val_zero]
    norm_num [live, liveMass, mass, prob, q, allowed, Fin.sum_univ_two]
  · simp only [normalizer, liveMass_root, Matrix.cons_val_zero]
    norm_num [live, liveMass, mass, prob, q, allowed, Fin.sum_univ_two]

end CSLibExtTest.MachineLearning.MaskedDecoding
