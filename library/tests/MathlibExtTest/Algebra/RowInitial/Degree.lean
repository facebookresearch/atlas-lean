/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Algebra.RowInitial.Degree

open RowInitial MvPolynomial

-- The tagged identity substitution preserves nonvanishing even for inhomogeneous polynomials.
example {σ K : Type} [Field K] (o : MonomialOrder σ) (f : MvPolynomial σ K) (hf : f ≠ 0) :
    tagged X f ≠ 0 := by
  apply tagged_ne_zero o X hf 0
  · simp [o.degree_X]
  · simp [o.degree_X, X_ne_zero]
