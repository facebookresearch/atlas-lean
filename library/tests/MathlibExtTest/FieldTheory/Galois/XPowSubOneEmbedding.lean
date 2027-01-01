/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Galois.XPowSubOneEmbedding

/-!
# Tests: the Galois group of `X ^ n - 1` embeds in `(ZMod n)ˣ`

The examples apply the theorem to splitting fields of `X ^ 4 - 1` and `X ^ 1 - 1` over `ℚ`, and of
`X ^ 2 - 1` over `ZMod 3`.
-/

namespace MathlibExtTest.FieldTheory.Galois.XPowSubOneEmbedding

open Polynomial Polynomial.IsSplittingField

/-- A splitting field of `X ^ 4 - 1` over `ℚ` holds a primitive fourth root of unity, and its
Galois group embeds in `(ZMod 4)ˣ`. -/
example :
    (∃ ζ : (X ^ 4 - 1 : ℚ[X]).SplittingField, IsPrimitiveRoot ζ 4) ∧
      ∃ χ : Gal((X ^ 4 - 1 : ℚ[X]).SplittingField/ℚ) →* (ZMod 4)ˣ, Function.Injective χ := by
  obtain ⟨h1, -, -, χ, hχ, -⟩ :=
    X_pow_sub_one_galois_embedding 4 ℚ (X ^ 4 - 1 : ℚ[X]).SplittingField
      (by rw [ringChar.eq_zero]; norm_num)
  exact ⟨h1, χ, hχ⟩

/-- For `n = 1`, the primitive root `1` generates the splitting field. -/
example : Algebra.adjoin ℚ {(1 : (X ^ 1 - 1 : ℚ[X]).SplittingField)} = ⊤ :=
  (X_pow_sub_one_galois_embedding 1 ℚ (X ^ 1 - 1 : ℚ[X]).SplittingField
    (by rw [ringChar.eq_zero]; norm_num)).2.1 1 IsPrimitiveRoot.one

/-- In characteristic `3`, a splitting field of `X ^ 2 - 1` is Galois over `ZMod 3`. -/
example : IsGalois (ZMod 3) (X ^ 2 - 1 : (ZMod 3)[X]).SplittingField :=
  (X_pow_sub_one_galois_embedding 2 (ZMod 3) (X ^ 2 - 1 : (ZMod 3)[X]).SplittingField
    (by rw [ZMod.ringChar_zmod_n]; norm_num)).2.2.1

end MathlibExtTest.FieldTheory.Galois.XPowSubOneEmbedding
