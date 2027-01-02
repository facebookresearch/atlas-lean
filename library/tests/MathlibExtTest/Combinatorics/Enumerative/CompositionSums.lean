/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import MathlibExt.Combinatorics.Enumerative.CompositionSums

open MetaMathlibExt.coloredCompositionCount_eq_partialBell (sum_zero sum_succ)

-- Splitting at the first part gives both a nonempty tail and an empty one.
example {M : Type*} [inst : AddCommMonoid M] (f : List ℕ → M) :
    ∑ c : Composition 2, f c.blocks = f [1, 1] + f [2] := by
  rw [sum_succ 1, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, sum_succ 0 (fun l => f (1 :: l)), Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, sum_zero (fun l => f (1 :: 1 :: l)), sum_zero (fun l => f (2 :: l))]
