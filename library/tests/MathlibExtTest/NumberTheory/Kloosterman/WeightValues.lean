/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Kloosterman.WeightValues

/-! # Degree sums in characteristic two -/

open Polynomial Finset MetaMathlibExt.Kloosterman

variable (ψ : AddChar (ZMod 2) ℂ) (hψ : Function.Injective ψ)
  (s : ℕ → Finset (ZMod 2)[X]) (hs : ∀ n P, P ∈ s n ↔ P.Monic ∧ P.natDegree = n)

include hψ hs

example : ∑ P ∈ s 1, weight ψ 1 1 P = complete ψ 1 1 :=
  weight_values ψ 1 1 hψ one_ne_zero one_ne_zero 1 _ (hs 1)

example : ∑ P ∈ s 2, weight ψ 1 1 P = 2 := by
  simpa using weight_values ψ 1 1 hψ one_ne_zero one_ne_zero 2 _ (hs 2)

example (n : ℕ) : ∑ P ∈ s (n + 3), weight ψ 1 1 P = 0 := by
  simpa using weight_values ψ 1 1 hψ one_ne_zero one_ne_zero (n + 3) _ (hs _)
