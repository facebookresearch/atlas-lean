/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic

/-!
# Open lemniscates of complex polynomials

The open lemniscate `{z : |f(z)| < 1}` of a complex polynomial `f`, the set of Erdős Problem 1046.

## References

* T. F. Bloom, *Erdős Problems*, Problem #1046, <https://www.erdosproblems.com/1046>.
-/

@[expose] public section

namespace MathlibExt.Analysis.ConnectedLemniscateRadiusTwoErdosProblem1046Wanted

/-- The open lemniscate `E = {z : |f(z)| < 1}` of a complex polynomial. -/
def lemniscate (f : Polynomial ℂ) : Set ℂ :=
  {z | ‖f.eval z‖ < 1}

end MathlibExt.Analysis.ConnectedLemniscateRadiusTwoErdosProblem1046Wanted
