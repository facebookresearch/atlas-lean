/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Category.ModuleCat.QuotientUnit

/-!
# Scalar extension kills ideal multiples

Check the quotient map case on multiplication by a single element.
-/

open CategoryTheory ModuleCat

universe u

example {R : Type u} [CommRing R] (I : Ideal R) (r : R) (hr : r ∈ I)
    (M : ModuleCat.{u} R) : (extendScalars (Ideal.Quotient.mk I)).map (r • 𝟙 M) = 0 := by
  apply extendScalars_map_zero _ Ideal.Quotient.mk_surjective
  rw [Ideal.mk_ker]
  rintro _ ⟨x, rfl⟩
  exact Submodule.smul_mem_smul hr (Submodule.mem_top (x := x))
