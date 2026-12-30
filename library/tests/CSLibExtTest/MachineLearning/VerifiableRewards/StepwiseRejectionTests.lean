/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.StepwiseRejection
import Mathlib.Tactic.NormNum

/-!
# Tests for checking each step or the whole solution

* For $10$ independent steps that each pass with probability $1/2$, checking whole solutions takes
  $10 \cdot 2^{10} = 10240$ step draws on average and checking each step takes $20$.
* For two first steps $A$ (true) and $B$ (false) of probability $1/2$, accepted with probability
  $1$, and a second step that passes with probability $1/10$ after $A$ and $1$ after $B$, checking
  whole solutions gives $A$ the probability $1/11$ with $40/11$ step draws on average, and checking
  each step gives it $1/2$ with $13/2$ step draws on average.

The examples have no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.StepwiseRejection

open Finset Cslib.MachineLearning.VerifiableRewards.StepwiseRejection

/-- For $10$ independent steps that each pass with probability $1/2$, checking whole solutions takes
$10 \cdot 2^{10} = 10240$ step draws on average and checking each step takes $20$. -/
example :
    (10 : ℝ) / ∑ y : Fin 10 → Bool, ∏ t : Fin 10,
        (fun (_ : ℕ) (_ : Bool) => (1 / 2 : ℝ)) t (y t) *
          (fun (_ : ℕ) (s : Bool) => if s then (1 : ℝ) else 0) t (y t) = 10240 ∧
    ∑ y : Fin 10 → Bool,
      stepLaw (fun _ _ _ => 1 / 2) (fun _ _ s => if s then 1 else 0) 10 y *
        ∑ t : Fin 10, (passProb (fun _ _ _ => 1 / 2) (fun _ _ s => if s then 1 else 0) t
          (prefixOf y t))⁻¹ = 20 := by
  have hpass : ∀ t : ℕ, 0 < ∑ s : Bool, (fun (_ : ℕ) (_ : Bool) => (1 / 2 : ℝ)) t s *
      (fun (_ : ℕ) (s : Bool) => if s then (1 : ℝ) else 0) t s := fun t => by
    simp
  obtain ⟨-, h2, h3⟩ := independent_steps _ _ 10 hpass
  refine ⟨?_, ?_⟩
  · rw [h3]; simp; norm_num
  · rw [h2]; simp; norm_num

-- the first step: probability 1/2 each, accepted with probability 1
private noncomputable def q2 : (t : ℕ) → (Fin t → Bool) → Bool → ℝ := fun _ _ _ => 1 / 2

-- the second step passes with probability 1/10 after `true` and 1 after `false`
private noncomputable def a2 : (t : ℕ) → (Fin t → Bool) → Bool → ℝ :=
  fun t h _ => if h0 : 0 < t then (if h ⟨0, h0⟩ then 1 / 10 else 1) else 1

-- sums over the solutions of two steps
private theorem sum_two (f : (Fin 2 → Bool) → ℝ) :
    ∑ y, f y = f ![true, true] + f ![true, false] + (f ![false, true] + f ![false, false]) := by
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.sum_bool]
  rfl

/-- For two first steps $A$ (true) and $B$ (false) of probability $1/2$, accepted with probability
$1$, and a second step that passes with probability $1/10$ after $A$ and $1$ after $B$, checking
whole solutions gives $A$ the probability $1/11$ with $40/11$ step draws on average, and checking
each step gives it $1/2$ with $13/2$ step draws on average. -/
example :
    wholeLaw q2 a2 2 ![true, true] + wholeLaw q2 a2 2 ![true, false] = 1 / 11 ∧
    (2 : ℝ) / ∑ y : Fin 2 → Bool, ∏ t : Fin 2,
      q2 t (prefixOf y t) (y t) * a2 t (prefixOf y t) (y t) = 40 / 11 ∧
    stepLaw q2 a2 2 ![true, true] + stepLaw q2 a2 2 ![true, false] = 1 / 2 ∧
    ∑ y : Fin 2 → Bool, stepLaw q2 a2 2 y * ∑ t : Fin 2, (passProb q2 a2 t (prefixOf y t))⁻¹ =
      13 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [wholeLaw]
    rw [sum_two]
    simp [q2, a2, prefixOf, Fin.prod_univ_two]
    norm_num
  · rw [sum_two]
    simp [q2, a2, prefixOf, Fin.prod_univ_two]
    norm_num
  · simp [stepLaw, q2, a2, passProb, prefixOf, Fin.prod_univ_two]
    norm_num
  · rw [sum_two]
    simp [stepLaw, q2, a2, passProb, prefixOf, Fin.prod_univ_two, Fin.sum_univ_two]
    norm_num

end CSLibExtTest.MachineLearning.VerifiableRewards.StepwiseRejection
