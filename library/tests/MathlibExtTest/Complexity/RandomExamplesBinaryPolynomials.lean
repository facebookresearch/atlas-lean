/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RandomExamplesBinaryPolynomials

open BooleanCube Finset
open scoped BigOperators

example {n m : ℕ} (F C : Finset (Finset (Fin n))) (t : C ⊆ F) (h : ∀ S ∈ F, S.card ≤ 2) :
    let eval := fun (D : Finset (Finset (Fin n))) (x : Finset (Fin n)) =>
      ∑ S ∈ D, if S ⊆ x then (1:ZMod 2) else 0
    (𝔼 s : Fin m → Finset (Fin n), if ∃ D ∈ F.powerset, D ≠ C ∧ ∀ i, eval D (s i) = eval C (s i)
      then (1:ℝ) else 0) ≤ (2^F.card-1)*(1-1/2^2)^m := random_examples_binary_polynomials F C t h
