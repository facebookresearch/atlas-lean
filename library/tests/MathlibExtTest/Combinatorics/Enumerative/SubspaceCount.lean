/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SubspaceCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions

open Module MathlibExt Submodule

-- Stanley's coordinate-space statement, with no constraint on the dimension parameter.
example (K : Type*) [Field K] [Finite K] (n k : ℕ) :
    Nat.card {W : Submodule K (Fin n → K) // finrank K W = k} = gaussBinom (Nat.card K) n k := by
  rw [card_submodule_finrank_eq_gaussBinom, finrank_fintype_fun_eq_card, Fintype.card_fin]

-- The two-dimensional subspaces of the binary four-dimensional space.
example : Nat.card {W : Submodule (ZMod 2) (Fin 4 → ZMod 2) // finrank (ZMod 2) W = 2} = 35 := by
  rw [card_submodule_finrank_eq_gaussBinom, Nat.card_zmod, finrank_fintype_fun_eq_card,
    Fintype.card_fin]
  decide

variable (K V : Type*) [Field K] [Finite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

example : Nat.card {W : Submodule K V // finrank K W = 0} = 1 := by
  rw [card_submodule_finrank_eq_gaussBinom, gaussBinom_zero_right]

example : Nat.card {W : Submodule K V // finrank K W = finrank K V + 1} = 0 := by
  rw [card_submodule_finrank_eq_gaussBinom, gaussBinom_eq_zero_of_lt _ _ _ (Nat.lt_succ_self _)]
