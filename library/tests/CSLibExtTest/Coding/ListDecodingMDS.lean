/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Coding.ListDecodingMDS

open Cslib.CodingTheory

-- A code containing only zero has no pair of distinct codewords.
example (F : Type*) [Field F] [DecidableEq F] (n : ℕ) :
    (⊥ : LinearCode F (Fin n)).IsListDecodingMDS 1 := by
  intro _ c
  have h (j : Fin (1 + 1)) : (c j).val = 0 := (c j).property
  have h01 := c.injective (Subtype.ext ((h 0).trans (h 1).symm))
  exact (Fin.zero_ne_one h01).elim

-- The order-through-zero convention has no positive orders to check.
example (F : Type*) [Field F] [DecidableEq F] {n : ℕ} (C : LinearCode F (Fin n)) :
    C.IsListDecodingMDSUpTo 0 := fun _ h₁ h₀ ↦ by omega
