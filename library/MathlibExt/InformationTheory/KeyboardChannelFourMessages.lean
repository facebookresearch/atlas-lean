/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace InformationTheory
open Finset

private def score (x y : Fin 9) : ℕ :=
  if x = y then (if x = 0 ∨ x = 8 then 9 else 8)
  else if x.val + 1 = y.val ∨ y.val + 1 = x.val then 1 else 0

private def success (f : Fin 4 → Fin 9) (g : Fin 9 → Fin 4) : ℕ :=
  ∑ m, ∑ y, if g y = m then score (f m) y else 0

private lemma ceiling (f : Fin 4 → Fin 9) (g : Fin 9 → Fin 4) : success f g ≤ 39 := by
  let kept := univ.filter fun y : Fin 9 => f (g y) = y
  have book : kept.card ≤ 4 := by
    apply (card_le_card_of_injOn g (t := univ) (fun _ _ => mem_univ _ ) ?_).trans
      (show (univ : Finset (Fin 4)).card ≤ 4 by decide)
    intro i hi j hj eq
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp hj).2
    exact a.symm.trans ((congrArg f eq).trans b)
  let I := fun y : Fin 9 => if f (g y) = y then (1:ℕ) else 0
  let E := fun y : Fin 9 => if y = 0 ∨ y = 8 then (1:ℕ) else 0
  have num : (∑ y, I y) = kept.card := by simp [I, kept, sum_boole]
  have ends : (∑ y, E y) = 2 := by decide
  have row (y : Fin 9) : score (f (g y)) y ≤ 1 + 7 * I y + E y := by
    by_cases h : f (g y) = y
    · simp only [score, I, h, ite_true, E]; split_ifs <;> decide
    · simp only [score, I, ite_eq_right h, mul_zero, add_zero, E]; split_ifs <;> decide
  calc
    success f g = ∑ y, score (f (g y)) y := by
      unfold success; rw [sum_comm]; simp
    _ ≤ ∑ y, (1 + 7 * I y + E y) := sum_le_sum fun y _ => row y
    _ = 9 + 7 * kept.card + 2 := by
      rw [sum_add_distrib, sum_add_distrib, ←mul_sum, num, ends]; simp
    _ ≤ _ := by omega

/-- **Deterministic four-message codes on the nine-key noisy keyboard have optimal average
error one in forty.**
The nine keys form a path. Each available one-step move occurs with probability one tenth;
the remaining probability stays on the key. With four equiprobable messages and one use,
no deterministic encoder `Fin 4 → Fin 9` and decoder `Fin 9 → Fin 4` (always outputting a
message, with no erasure) can have more than 39 successful outcomes in 40 equally weighted
units. Randomized codes are not covered. The bound is attained by transmitting keys 0, 3, 5
and 8. Repeated code letters are allowed in the converse. Every channel row is checked to have
total weight ten.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.3, p. 460, asks for the smallest average error with four
messages on the specified nine-letter keyboard. The optimal value, witnessing code and
converse are proved here for deterministic one-use codes.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem keyboard_channel_four_messages :
    let W := fun x y : Fin 9 => if x = y then (if x = 0 ∨ x = 8 then 9 else 8)
      else if x.val + 1 = y.val ∨ y.val + 1 = x.val then 1 else (0 : ℕ)
    let win := fun (f : Fin 4 → Fin 9) (g : Fin 9 → Fin 4) =>
      ∑ m, ∑ y, if g y = m then W (f m) y else 0
    (∀ x, ∑ y, W x y = 10) ∧
      win ![0, 3, 5, 8] ![0, 0, 1, 1, 1, 2, 2, 3, 3] = 39 ∧
      ∀ f g, win f g ≤ 39 := by
  intro W win
  refine ⟨?_, ?_, ceiling⟩
  · decide
  · decide

end InformationTheory
