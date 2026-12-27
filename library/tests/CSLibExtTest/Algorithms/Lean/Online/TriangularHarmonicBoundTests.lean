/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Online.TriangularHarmonicBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for the harmonic upper bound on triangular instances

With two offline vertices, the greedy matcher, which takes the free neighbour of smallest index,
matches both arrivals on the identity instance and one arrival on the swapped instance, where its
first choice is the only neighbour of the second arrival. Its average, `3 / 2`, equals the bound
`2 - (H 2 - H 1)` at `s = 1`. With three offline vertices its average, `13 / 6`, again equals the
bound at `s = 1`.
-/

namespace CSLibExtTest.Algorithms.Lean.Online.TriangularHarmonicBound

open Cslib.Algorithms.Lean.Online.MatchingLowerBound
open Cslib.Algorithms.Lean.Online.TriangularHarmonicBound

-- The two triangular instances on two offline vertices.
example : triangular (Equiv.refl (Fin 2)) = [[0, 1], [1]] := by decide
example : triangular (Equiv.swap (0 : Fin 2) 1) = [[0, 1], [0]] := by decide

-- Greedy matches both arrivals on the first instance and one on the second.
example : matched greedyMatcher [] [] (triangular (Equiv.refl (Fin 2))) = 2 := by decide
example : matched greedyMatcher [] [] (triangular (Equiv.swap (0 : Fin 2) 1)) = 1 := by decide

-- Over both permutations, greedy matches three arrivals.
example : (∑ π : Equiv.Perm (Fin 2), matched greedyMatcher [] [] (triangular π)) = 3 := by decide

-- The bound at `n = 2` and `s = 1` is `3 / 2`.
private theorem bound_two : (2 : ℝ) - 1 * ((harmonic 2 : ℝ) - harmonic 1) = 3 / 2 := by
  norm_num [harmonic, Finset.sum_range_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_one]

-- The theorem at `n = 2`, `s = 1`: greedy's average is at most `3 / 2`.
example :
    (∑ π : Equiv.Perm (Fin 2), (matched greedyMatcher [] [] (triangular π) : ℝ)) / 2 ≤ 3 / 2 := by
  have h := (harmonic_upper_bound_triangular (n := 2) (by decide) greedyMatcher
    (s := 1) (by decide)).2
  have hb := bound_two
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.factorial] at h
  norm_num at h ⊢
  linarith

-- With three offline vertices, greedy matches 13 arrivals over the six instances: its average,
-- `13 / 6`, equals the bound `3 - (H 3 - H 1)` at `s = 1`.
example : (∑ π : Equiv.Perm (Fin 3), matched greedyMatcher [] [] (triangular π)) = 13 := by decide

example : (3 : ℝ) - 1 * ((harmonic 3 : ℝ) - harmonic 1) = 13 / 6 := by
  norm_num [harmonic, Finset.sum_range_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_one]

end CSLibExtTest.Algorithms.Lean.Online.TriangularHarmonicBound
