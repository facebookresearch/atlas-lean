/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.TripleSampleSeparation
import Mathlib.Tactic

/-! # An asymmetric least distinguishable pair

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012, §7.3.1, Proposition 7.14, p. 225, concerns a hybrid upper bound. These exact three-draw calculations check the separate lower bound. -/

open MathlibExt.Probability.TripleSampleSeparation
open MathlibExt.Probability.MarkovMixing (tvDist)
open MathlibExt.Probability.FiniteStatisticalDistance (productMass)
namespace TripleSampleSeparationTest

private def toss (a : ℝ) (b : Bool) := if b then a else 1-a

-- At distance 3/7 the extremizing midpoint is 5/14, not 1/2. Count all eight ordered triples.
example : excess (toss (1/7)) (toss (4/7)) = 3/7 ∧
    excess (draws (toss (1/7))) (draws (toss (4/7))) = 27/49 ∧
    excess (draws (toss (2/7))) (draws (toss (5/7))) = 207/343 := by
  norm_num [excess, MathlibExt.Combinatorics.Coding.LosslessCondenserExpansion.tv,
    draws, toss, Fintype.sum_prod_type]

example : floorGap (3/7) = 27/49 ∧ floorGap 0 = 0 ∧ floorGap 1 = 1 := by
  have e : Real.sqrt (4-3*(3/7 : ℝ)^2) = 13/7 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [floorGap,e]

-- The same lower bound applies to any pair of finite-alphabet probability laws, not just bits.
example {X : Type} [Fintype X] (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (P : ∑ x, p x = 1) (Q : ∑ x, q x = 1) (h : tvDist p q = 3/7) :
    27/49 ≤ tvDist (productMass (fun _ : Fin 3 ↦ p)) (productMass (fun _ : Fin 3 ↦ q)) := by
  have H := lower p q hp hq P Q
  rw [h] at H
  have e : Real.sqrt (4-3*(3/7 : ℝ)^2) = 13/7 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [floorGap,e] at H ⊢; linarith

end TripleSampleSeparationTest
