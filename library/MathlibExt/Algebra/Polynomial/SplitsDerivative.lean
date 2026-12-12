/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial

/-!
# The derivative of a real polynomial with only real zeros

A real polynomial of degree `m` with `m` real zeros, counted with multiplicity, has a derivative
of degree `m - 1` with at least `m - 1` real zeros, by Rolle's theorem. Hence the derivative has
only real zeros.
-/

@[expose] public section

namespace MetaMathlibExt

open Polynomial

/-- **Rolle's theorem for polynomials with real zeros.** If a real polynomial `p` splits over `ℝ`,
that is, all of its zeros counted with multiplicity are real, then so does its derivative. -/
public theorem splits_derivative {p : ℝ[X]} (hp : p.Splits) : (derivative p).Splits := by
  rw [splits_iff_card_roots] at hp ⊢
  have h1 := card_roots_le_derivative p
  have h2 := natDegree_derivative_le p
  have h3 := card_roots' (derivative p)
  omega

end MetaMathlibExt
