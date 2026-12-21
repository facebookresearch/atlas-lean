/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.AverageListRadius
import Mathlib.Tactic

namespace AverageListRadiusTest

open MathlibExt.Combinatorics.Coding.ListDecoding Finset

private abbrev W := Fin 3 → Bool
private def zero : W := ![false,false,false]
private def a : W := ![true,false,false]
private def b : W := ![false,true,true]
private def C : Finset W := {zero,a,b}

-- No radius-one ball contains all three, since a and b differ in all positions.
-- Their distances to zero are 0, 1, 2: the mean is exactly one, not greater than one.
example : IsListDecodable C 1 2 ∧ ¬ IsAverageListDecodable C 1 2 := by
  constructor
  · unfold IsListDecodable; decide +kernel
  · intro h
    have hh := h zero C (Subset.rfl) (by decide : C.card = 2 + 1)
    have hd : ∑ c ∈ C, hammingDist zero c = 3 := by decide +kernel
    have hd' : ∑ c ∈ C, (hammingDist zero c : ℝ) = 3 := by exact_mod_cast hd
    rw [hd'] at hh
    norm_num at hh

-- A nonvacuous reverse implication: every six of the eight words are constrained.
example : IsAverageListDecodable (univ : Finset W) (1 / 3) 5 := by
  have h : IsListDecodable (univ : Finset W) 1 4 := by unfold IsListDecodable; decide +kernel
  have h' := average_of_ball_bound (C := (univ : Finset W)) (M := 5) (L := 4)
    (r := 1) (g := 2 / 3) (by norm_num) (by norm_num) (by norm_num) (by simpa using h)
  convert h' using 1; norm_num

end AverageListRadiusTest
