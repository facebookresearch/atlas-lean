/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetOddProgressionInverse
import Mathlib.Tactic.NormNum

open MetaMathlibExt

-- The inverse theorem applied through condition (a) to `{1, 3, 5, 7, 9}` with `h = 4`.
example : orderedFinset (fun i : Fin 5 => 2 * ((i : ℕ) : ℤ) + 1) =
    scaleFinset 1 (oddProgression 5) := by
  have hmono : StrictMono (fun i : Fin 5 => 2 * ((i : ℕ) : ℤ) + 1) := by
    intro i j hij
    have : (i : ℕ) < j := hij
    change 2 * ((i : ℕ) : ℤ) + 1 < 2 * ((j : ℕ) : ℤ) + 1
    omega
  have hpos : ∀ i : Fin 5, 0 < 2 * ((i : ℕ) : ℤ) + 1 := fun i => by omega
  have hset : orderedFinset (fun i : Fin 5 => 2 * ((i : ℕ) : ℤ) + 1) = {1, 3, 5, 7, 9} := by
    decide +kernel
  have hcard : ((restrictedSignedSumset 4
      (orderedFinset fun i : Fin 5 => 2 * ((i : ℕ) : ℤ) + 1)).card : ℤ) =
        2 * ((4 : ℕ) : ℤ) * ((5 : ℕ) : ℤ) - ((4 : ℕ) : ℤ) ^ 2 + 1 := by
    rw [hset, show (restrictedSignedSumset 4 {1, 3, 5, 7, 9}).card = 25 by decide +kernel]
    norm_num
  have hap : IsIndexedAP (fun i : Fin 5 => 2 * ((i : ℕ) : ℤ) + 1) 2 := by
    refine ⟨by norm_num, fun i j hij => ?_⟩
    change 2 * ((j : ℕ) : ℤ) + 1 = 2 * ((i : ℕ) : ℤ) + 1 + 2
    omega
  have h := eq_scaled_oddProgression_of_extremal 4 5 (by norm_num) (by norm_num) _ hmono hpos
    hcard (Or.inl ⟨2, hap⟩)
  simpa using h
