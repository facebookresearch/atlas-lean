/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.FiniteLossySourceConverse
import Mathlib.Tactic.NormNum

open InformationTheory
open scoped ENNReal NNReal

-- The rate-distortion function of a binary source is nonincreasing in the budget.
example (p : PMF Bool) (d : Bool → Bool → ℝ≥0) : Antitone (finiteRateDistortion p d) :=
  (finiteLossySourceConverse p d).1

-- Convexity at the midpoint of two budgets.
example (p : PMF Bool) (d : Bool → Bool → ℝ≥0) (a b : ℝ) :
    finiteRateDistortion p d (((1 / 2 : ℝ≥0) : ℝ) * a + (1 - ((1 / 2 : ℝ≥0) : ℝ)) * b) ≤
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) * finiteRateDistortion p d a +
        ((1 - 1 / 2 : ℝ≥0) : ℝ≥0∞) * finiteRateDistortion p d b :=
  (finiteLossySourceConverse p d).2.1 a b (1 / 2) (by norm_num)

-- A code with a single message that meets the budget forces rate zero.
example (p : PMF Bool) (d : Bool → Bool → ℝ≥0) (enc : (Fin 1 → Bool) → PMF (Fin 1))
    (dec : Fin 1 → PMF (Fin 1 → Bool)) (D : ℝ)
    (h : (∑ x : Fin 1 → Bool, (∏ i, (p (x i)).toReal) * ∑ m : Fin 1, ((enc x) m).toReal *
      ∑ y : Fin 1 → Bool, ((dec m) y).toReal * ((∑ i, (d (x i) (y i) : ℝ)) / (1 : ℕ))) ≤ D) :
    finiteRateDistortion p d D = 0 := by
  have := (finiteLossySourceConverse p d).2.2 1 1 one_pos one_pos enc dec D h
  simpa using this

-- A one-message code with constant encoder and decoder meets the zero budget under the zero
-- distortion, so the rate-distortion function vanishes there.
example (p : PMF Bool) : finiteRateDistortion p (fun _ (_ : Bool) ↦ (0 : ℝ≥0)) 0 = 0 := by
  have h := (finiteLossySourceConverse p (fun _ (_ : Bool) ↦ (0 : ℝ≥0))).2.2 1 1 one_pos one_pos
    (fun _ ↦ PMF.pure 0) (fun _ ↦ PMF.pure fun _ ↦ false) 0 (by simp)
  simpa using h
