/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.LossVariation
import Mathlib.Tactic.NormNum

/-!
# Tests for the loss-variation bound

A three-player coordination game with two actions each, in which player `0` loses `1` when its
action differs from player `1`'s and `0` otherwise, so its losses lie in `[0, 1]`:
* for any two mixed profiles, player `0`'s loss vector moves by at most half the `ℓ₁` movement of
  players `1` and `2`;
* along any sequence of mixed profiles, the summed squared variation of its loss vectors is at most
  twice the summed squared movement of players `1` and `2`.
-/

namespace MathlibExtTest.GameTheory.LossVariation

open MathlibExt.GameTheory.LossVariation Finset Convexity
open MathlibExt.GameTheory.MixedNashExistence (expectedPayoff)

-- Player `0` loses when it miscoordinates with player `1`.
private def coord (_ : Fin 3) (s : Fin 3 → Fin 2) : ℝ := if s 0 = s 1 then 0 else 1

private theorem coord_mem (s : Fin 3 → Fin 2) : 0 ≤ coord 0 s ∧ coord 0 s ≤ 1 := by
  unfold coord
  split_ifs <;> norm_num

example (x y : Fin 3 → StdSimplex ℝ (Fin 2)) (a : Fin 2) :
    |expectedPayoff (A := fun _ => Fin 2) coord (Function.update x 0 (StdSimplex.single a)) 0 -
      expectedPayoff (A := fun _ => Fin 2) coord (Function.update y 0 (StdSimplex.single a)) 0| ≤
      1 / 2 * ∑ j ∈ univ.erase 0, ∑ b, |(x j).weights b - (y j).weights b| :=
  ((lossVector_sub_le (A := fun _ => Fin 2) coord 0 coord_mem).1 x y a).1

example (x : ℕ → Fin 3 → StdSimplex ℝ (Fin 2)) (T : ℕ) :
    ∑ t ∈ range T, (⨆ a : Fin 2,
        |expectedPayoff (A := fun _ => Fin 2) coord
            (Function.update (x (t + 1)) 0 (StdSimplex.single a)) 0 -
          expectedPayoff (A := fun _ => Fin 2) coord
            (Function.update (x t) 0 (StdSimplex.single a)) 0|) ^ 2 ≤
      2 * ∑ j ∈ univ.erase 0, ∑ t ∈ range T,
        (∑ b, |(x (t + 1) j).weights b - (x t j).weights b|) ^ 2 := by
  have h := (lossVector_sub_le (A := fun _ => Fin 2) coord 0 coord_mem).2 x T
  have hc : ((Fintype.card (Fin 3) : ℝ) - 1) = 2 := by norm_num
  rwa [hc] at h

end MathlibExtTest.GameTheory.LossVariation
