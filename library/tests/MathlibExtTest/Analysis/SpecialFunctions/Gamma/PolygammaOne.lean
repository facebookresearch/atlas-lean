/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Gamma.PolygammaOne

/-!
# The polygamma values at `1`: API checks
-/

@[expose] public section

#check @Complex.iteratedDeriv_digamma
#check @Complex.iteratedDeriv_digamma_one

/-- The trigamma value `ψ'(1) = ζ(2)`. -/
example : iteratedDeriv 1 Complex.digamma 1 = riemannZeta 2 := by
  rw [Complex.iteratedDeriv_digamma_one le_rfl]
  norm_num
