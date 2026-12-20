/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.FieldTheory.Galois.NormalSubgroupFixedField
import Mathlib.FieldTheory.Finite.GaloisField

/-! Tests for normal subgroups and Galois fixed fields: a concrete extension of finite fields, in
which every subgroup is normal; the normality of the fixing subgroup of a normal intermediate field;
the order of the Galois group of a fixed field; and the stability of the fixed field of a normal
subgroup under the whole Galois group. -/

open IntermediateField

-- The extension `GaloisField 2 4` of `ZMod 2` (the field with 16 elements over the field with two)
-- has a cyclic, hence commutative, Galois group, so every subgroup is normal: every fixed field
-- is normal and Galois over `ZMod 2`, with Galois group the quotient.
example (H : Subgroup Gal(GaloisField 2 4/ZMod 2)) :
    Normal (ZMod 2) (fixedField H) ∧ IsGalois (ZMod 2) (fixedField H) ∧
      Nonempty (Gal(GaloisField 2 4/ZMod 2) ⧸ H ≃* Gal(fixedField H/ZMod 2)) := by
  obtain ⟨hiff, hquot⟩ := IsGalois.normal_fixedField_iff_and_quotient_mulEquiv H
  obtain ⟨hgal, e, -⟩ := hquot
  exact ⟨hiff.2 inferInstance, hgal, ⟨e⟩⟩

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]

-- An intermediate field that is normal over `F` is the fixed field of its fixing subgroup, so
-- that subgroup is normal.
example (K : IntermediateField F E) [Normal F K] : K.fixingSubgroup.Normal := by
  have hiff := (IsGalois.normal_fixedField_iff_and_quotient_mulEquiv K.fixingSubgroup).1
  rw [IsGalois.fixedField_fixingSubgroup K] at hiff
  exact hiff.1 inferInstance

-- For a normal subgroup `H`, the Galois group of the fixed field over `F` has as many elements
-- as `H` has cosets.
example (H : Subgroup Gal(E/F)) [H.Normal] : Nat.card Gal(fixedField H/F) = H.index := by
  obtain ⟨-, e, -⟩ := (IsGalois.normal_fixedField_iff_and_quotient_mulEquiv H).2
  exact (Nat.card_congr e.toEquiv).symm

-- For a normal subgroup `H`, the restriction formula shows that every automorphism of `E` over
-- `F` maps the fixed field of `H` into itself.
example (H : Subgroup Gal(E/F)) [H.Normal] (σ : Gal(E/F)) {x : E} (hx : x ∈ fixedField H) :
    σ x ∈ fixedField H := by
  obtain ⟨-, e, he⟩ := (IsGalois.normal_fixedField_iff_and_quotient_mulEquiv H).2
  rw [← he σ ⟨x, hx⟩]
  exact (e σ ⟨x, hx⟩).2
