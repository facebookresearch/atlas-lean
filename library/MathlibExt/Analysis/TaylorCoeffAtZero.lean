/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

/-!
# Taylor coefficients at the origin

The `n`-th Taylor coefficient `iteratedDeriv n f 0 / n!` of a function `f : ℂ → ℂ` at `0`, shared by
the Hayman–Lingham problems on univalent functions (Problems 6.9 and 6.14). It keeps the name it had
in `WantedExt.Analysis.PolyaSchoenbergConvolutionAMR22Problem6009Wanted`.
-/

@[expose] public section

namespace MathlibExt.Analysis.PolyaSchoenbergConvolutionAMR22Problem6009Wanted

/-- The `n`-th Taylor coefficient of `f` at `0`. -/
noncomputable def taylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f 0 / n.factorial

end MathlibExt.Analysis.PolyaSchoenbergConvolutionAMR22Problem6009Wanted
