/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LambekMoserOrbits

open Polynomial

example (c : ℤ) : Pairwise (fun i j : ℕ ↦ IsCoprime
    ((1 + X*(X-1) : ℤ[X]).eval^[i] c) ((1 + X*(X-1) : ℤ[X]).eval^[j] c)) :=
  (pairwise_coprime_iterates_iff _).mpr ⟨1, Or.inl (by simp)⟩ c
