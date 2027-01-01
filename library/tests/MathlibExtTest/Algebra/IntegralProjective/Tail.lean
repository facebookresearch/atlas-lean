/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.IntegralProjective.Tail

open IntegralProjective

example (s : ℤ →ₗ[ℤ] ℤ →₀ ℤ) (hs : Function.LeftInverse (Finsupp.linearCombination ℤ id) s) :
    ∃ H : Finset ℤ, 1 ∈ H ∧ tail s H ≤ tail s {1} ∧ tail s {1} * tail s H = tail s H := by
  obtain ⟨H, hH, he⟩ := exists_tail_mul_eq s hs {1}
  exact ⟨H, hH (by simp), tail_antitone s hH, he⟩

example {R : Type} [Ring R] (s : R →ₗ[R] R →₀ R) (x r : R) :
    s x 0 * r ∈ tail s ∅ :=
  mul_mem_tail s (by simp) x r
