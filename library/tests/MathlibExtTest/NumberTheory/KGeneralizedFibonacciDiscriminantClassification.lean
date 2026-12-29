/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.KGeneralizedFibonacciDiscriminantClassification

open MetaMathlibExt Polynomial

example (F : ℤ → ℤ) (hz : ∀ i : ℤ, -1 ≤ i → i < 1 → F i = 0) (ho : F 1 = 1)
    (hr : ∀ i : ℤ, 1 < i → F i = ∑ j ∈ Finset.range 3, F (i - 1 - (j : ℤ))) :
    ∃ n : ℕ, |(X ^ 3 - ∑ i ∈ Finset.range 3, X ^ i : ℤ[X]).discr| = F n :=
  (abs_discr_kGeneralizedFibonacciPolynomial_mem_iff 3 (by decide) F hz ho hr).mpr (Or.inr rfl)

example (F : ℤ → ℤ) (hz : ∀ i : ℤ, -2 ≤ i → i < 1 → F i = 0) (ho : F 1 = 1)
    (hr : ∀ i : ℤ, 1 < i → F i = ∑ j ∈ Finset.range 4, F (i - 1 - (j : ℤ))) (n : ℕ) :
    |(X ^ 4 - ∑ i ∈ Finset.range 4, X ^ i : ℤ[X]).discr| ≠ F n := by
  intro h
  have := (abs_discr_kGeneralizedFibonacciPolynomial_mem_iff 4 (by decide) F hz ho hr).mp ⟨n, h⟩
  omega
