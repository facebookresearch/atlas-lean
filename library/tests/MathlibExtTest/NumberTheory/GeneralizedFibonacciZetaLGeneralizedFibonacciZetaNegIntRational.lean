/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedFibonacciZetaLGeneralizedFibonacciZetaNegIntRational
import Mathlib.Data.Int.Fib.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

open MetaMathlibExt

private theorem fib_is_order_two : IsLGeneralizedFibonacci 2 Int.fib := by
  refine ⟨fun n hlo hhi => ?_, Int.fib_one, fun n _ => ?_⟩
  · have : n = 0 := by omega
    simp [this]
  · have h := Int.fib_add_two (n - 2)
    simp [Finset.sum_range_succ]
    convert h using 1 <;> ring_nf

private theorem goldenRatio_characteristic :
    Real.goldenRatio ^ 2 = ∑ i ∈ Finset.range 2, Real.goldenRatio ^ i := by
  simp [Finset.sum_range_succ, Real.goldenRatio_sq, add_comm]

example (f : ℂ → ℂ)
    (hseries : ∀ s : ℂ, 0 < s.re →
      f s = ∑' j : ℕ, ((Int.fib ((j : ℤ) + 1) : ℂ) ^ (-s)))
    (hregular : ∀ s : ℂ, s ∉ lGeneralizedFibonacciZetaPoleSet 2 Real.goldenRatio →
      DifferentiableAt ℂ f s)
    (hneg : DifferentiableAt ℂ f (-1)) :
    ∃ q : ℚ, f (-1) = (q : ℂ) := by
  simpa using lGeneralizedFibonacciZeta_negInt_rational 2 le_rfl Int.fib fib_is_order_two
    Real.goldenRatio Real.one_lt_goldenRatio goldenRatio_characteristic 1 (by decide) f
    hseries hregular (by simpa using hneg)

example (f : ℂ → ℂ)
    (hseries : ∀ s : ℂ, 0 < s.re →
      f s = ∑' j : ℕ, ((Int.fib ((j : ℤ) + 1) : ℂ) ^ (-s)))
    (hregular : ∀ s : ℂ, s ∉ lGeneralizedFibonacciZetaPoleSet 2 Real.goldenRatio →
      DifferentiableAt ℂ f s)
    (hneg : DifferentiableAt ℂ f (-2)) :
    (f (-2)).im = 0 := by
  obtain ⟨q, hq⟩ := lGeneralizedFibonacciZeta_negInt_rational 2 le_rfl Int.fib fib_is_order_two
    Real.goldenRatio Real.one_lt_goldenRatio goldenRatio_characteristic 2 (by decide) f
    hseries hregular (by simpa using hneg)
  simpa using congrArg Complex.im hq
