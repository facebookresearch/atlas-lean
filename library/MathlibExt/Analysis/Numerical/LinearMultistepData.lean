/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Data of a linear multistep method

`LinearMultistepData` is the output interface for constructing a linear multistep method
from its coefficients. It gives names to the classification, polynomials and trace predicate.
-/

@[expose] public section

namespace MathlibExt.Analysis.Numerical

/-- **Output data for a $k$-step method.** The data consist of an explicitness proposition, two
real polynomials, and a predicate on sequences with a scalar vector field, starting mesh point,
right endpoint, step size and $k$ prescribed starting values. The record itself does not require
these data to come from any particular coefficients. -/
structure LinearMultistepData (k : ℕ) where
  /-- The proposition that the method is explicit. -/
  IsExplicit : Prop
  /-- The first characteristic polynomial. -/
  rho : Polynomial ℝ
  /-- The second characteristic polynomial. -/
  sigma : Polynomial ℝ
  /-- The trace predicate for a field `f`, initial mesh point `x₀`, right endpoint `X`, step `h`,
  starting samples, and a sequence of proposed iterates. -/
  IsTrace (f : ℝ → ℝ → ℝ) (x₀ X h : ℝ) (start : Fin k → ℝ) (y : ℕ → ℝ) : Prop

end MathlibExt.Analysis.Numerical
