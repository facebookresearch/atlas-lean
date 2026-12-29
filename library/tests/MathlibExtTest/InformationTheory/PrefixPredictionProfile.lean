/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PrefixPredictionProfile
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Two-bit cancellation and a null prefix

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3.2, Proposition 7.16, pp. 227–228; the two-bit masses, strict inequalities and null-prefix tie below are finite diagnostics devised here, not examples in the source.
-/

open Finset InformationTheory.PrefixPrediction
open MathlibExt.Probability.MarkovMixing (tvDist tvDist_eq_sum_abs_sub_div_two)

private lemma two (F : (Fin 2 → Bool) → ℝ) : ∑ w, F w =
    F ![true, true] + F ![true, false] + (F ![false, true] + F ![false, false]) := by
  have step {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) : ∑ w, f w =
      (∑ v, f (Fin.cons true v)) + ∑ v, f (Fin.cons false v) := by
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ ↦ Bool)) f, Fintype.sum_prod_type, Fintype.sum_bool]
    rfl
  rw [step, step, step]; simp
  rfl

private lemma one (F : (Fin 1 → Bool) → ℝ) : ∑ w, F w = F ![true] + F ![false] := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 1 ↦ Bool)) F, Fintype.sum_prod_type,
    Fintype.sum_bool]; simp; rfl

private noncomputable def weights (w : Fin 2 → Bool) : ℝ := if w 0 && w 1 then 13 / 16 else 1 / 16

-- Both coordinate predictors have advantage 3/8. The endpoint distance 9/16 is
-- strictly between this value and their sum 3/4, even though every atom is positive.
example : (∑ w, weights w) = 1 ∧ advantage weights 0 = 3 / 8 ∧ advantage weights 1 = 3 / 8 ∧
    tvDist weights (uniform 2) = 9 / 16 ∧ (3 / 8 : ℝ) < 9 / 16 ∧
    (9 / 16 : ℝ) < 3 / 8 + 3 / 8 := by
  norm_num [tvDist_eq_sum_abs_sub_div_two, advantage, cylinder, uniform, two, one, weights,
    List.ofFn_succ]

-- The first hybrid raises the mass at 10; the second lowers it past its starting mass.
example : hybrid weights 0 ![true, false] = 4 / 16 ∧ hybrid weights 1 ![true, false] = 7 / 16 ∧
    hybrid weights 2 ![true, false] = 1 / 16 := by
  norm_num [hybrid, cylinder, two, weights, List.ofFn_succ]

-- On a point mass at 11, the impossible prefix 0 gives a false tie; prefix 1 predicts true.
example : let p (w : Fin 2 → Bool) : ℝ := if w 0 && w 1 then 1 else 0
    best p [false] = false ∧ best p [true] = true := by
  norm_num [best, cylinder, two, List.ofFn_succ]

-- Accepting only 11 is globally optimal here: its signed gap is 9/16, not 3/8.
example : let T (w : Fin 2 → Bool) := w 0 && w 1
    accept weights T - accept (uniform 2) T = 9 / 16 := by
  norm_num [accept, uniform, two, weights]
