/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LargeAlphabetVarentropy
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open InformationTheory Real
open scoped BigOperators

-- One half of the mass is on the distinguished symbol; the other half is
-- shared among sixteen labels. Check the surprise levels, entropy and variance.
example : ∃ p : PMF (Fin 17),
    (p 0).toReal = 1 / 2 ∧
    (∀ j : Fin 16, (p j.succ).toReal = 1 / 32) ∧
    selfInformationNatsZeroExtension p 0 = log 2 ∧
    (∀ j : Fin 16, selfInformationNatsZeroExtension p j.succ = 5 * log 2) ∧
    shannonEntropyNats p = 3 * log 2 ∧
    (∑ i, (p i).toReal * (selfInformationNatsZeroExtension p i - shannonEntropyNats p) ^ 2) =
      4 * log 2 ^ 2 := by
  obtain ⟨p, h0, hrest, hH, hV⟩ :=
    (large_alphabet_varentropy.1 16 (by decide)).1
  have h32 (j : Fin 16) : (p j.succ).toReal = 1 / 32 := by
    convert hrest j using 1; norm_num
  have log16 : log (16 : ℝ) = 4 * log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have log32 : log (32 : ℝ) = 5 * log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  refine ⟨p, h0, h32, ?_, ?_, ?_, ?_⟩
  · rw [selfInformationNatsZeroExtension, h0, ite_eq_right (by norm_num),
      one_div, Real.log_inv, neg_neg]
  · intro j
    rw [selfInformationNatsZeroExtension, h32 j, ite_eq_right (by norm_num),
      one_div, Real.log_inv, neg_neg, log32]
  · calc
      _ = log 2 + log (16 : ℝ) / 2 := hH
      _ = _ := by rw [log16]; ring
  · calc
      _ = log (16 : ℝ) ^ 2 / 4 := hV
      _ = _ := by rw [log16]; ring
