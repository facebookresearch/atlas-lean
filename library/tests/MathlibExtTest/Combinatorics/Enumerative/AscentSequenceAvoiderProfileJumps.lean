/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Nat.Fib.Basic
import MathlibExt.Combinatorics.Enumerative.AscentSequenceAvoiderProfileJumps

/-!
# Tests for ascent sequences that avoid `120`, `201`, `210` and one more pattern

The path identities give statements about avoiding ascent sequences of every length, and the first
numbers of paths are checked.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.AscentSequenceAvoiderProfileJumps

open MetaMathlibExt AscentProfile

example (n : ℕ) : (ascentAvoiders {[1, 0, 0], [1, 2, 0], [2, 0, 1], [2, 1, 0]} (n + 1)).ncard =
    (ascentAvoiders {[1, 1, 0], [1, 2, 0], [2, 0, 1], [2, 1, 0]} (n + 1)).ncard := by
  rw [ncard_ascentAvoiders (by decide), ncard_ascentAvoiders (by decide)]
  exact paths_jump_eq n

example : (List.range 7).map (fun n => paths (jump false true false) n start) =
    [1, 2, 5, 13, 35, 98, 283] := by decide +kernel

example : (List.range 7).map (fun n => paths (jump true false false) n start) =
    [1, 2, 5, 13, 34, 89, 233] := by decide +kernel

example (n : ℕ) : paths (jump true false false) n start = Nat.fib (2 * n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rfl
    | 1 => decide
    | n + 2 =>
      have h := paths_jump_rec n
      rw [ih n (by omega), ih (n + 1) (by omega)] at h
      have h1 : Nat.fib (2 * (n + 2) + 1) = Nat.fib (2 * n + 3) + Nat.fib (2 * n + 4) :=
        Nat.fib_add_two
      have h2 : Nat.fib (2 * n + 4) = Nat.fib (2 * n + 2) + Nat.fib (2 * n + 3) := Nat.fib_add_two
      have h3 : Nat.fib (2 * n + 3) = Nat.fib (2 * n + 1) + Nat.fib (2 * n + 2) := Nat.fib_add_two
      rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega] at h
      omega

end MathlibExtTest.Combinatorics.Enumerative.AscentSequenceAvoiderProfileJumps
