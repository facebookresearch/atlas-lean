/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.IsAlgClosed.EmbedIntoComplex

/-! Tests for `MathlibExt.FieldTheory.IsAlgClosed.EmbedIntoComplex`. -/

namespace EmbedIntoComplexTest

#check @exists_ringHom_complex_comp_algebraMap_eq

/-- The rationals inside a field of cardinality at most `𝔠` extend to an embedding into `ℂ`. -/
example (F : Type) [Field F] [CharZero F] (hF : Cardinal.mk F ≤ Cardinal.continuum) :
    ∃ ι : F →+* ℂ, ι.comp (algebraMap ℚ F) = algebraMap ℚ ℂ :=
  exists_ringHom_complex_comp_algebraMap_eq hF (algebraMap ℚ ℂ)

end EmbedIntoComplexTest
