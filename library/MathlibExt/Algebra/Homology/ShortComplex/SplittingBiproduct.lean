/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Binary biproducts supplied by native short-complex splittings

The original middle object supplies a binary bicone on the two end objects. Its four
structure maps are the original maps, retraction and section. The native splitting
identity gives the limit and colimit properties of this actual bicone.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] {S : ShortComplex C}

/-- The original maps, retraction and section form a native binary bicone. -/
@[simps]
def binaryBicone (s : S.Splitting) : BinaryBicone S.X₁ S.X₃ where
  pt := S.X₂
  fst := s.r
  snd := S.g
  inl := S.f
  inr := s.s
  inl_fst := s.f_r
  inl_snd := S.zero
  inr_fst := s.s_r
  inr_snd := s.s_g

/-- The native splitting identity makes the actual middle object a binary biproduct. -/
def binaryBiconeIsBilimit (s : S.Splitting) : s.binaryBicone.IsBilimit :=
  isBinaryBilimitOfTotal s.binaryBicone s.id

/-- A native splitting supplies existence of the binary biproduct of its end objects. -/
theorem hasBinaryBiproduct (s : S.Splitting) : HasBinaryBiproduct S.X₁ S.X₃ :=
  hasBinaryBiproduct_of_total s.binaryBicone s.id

end CategoryTheory.ShortComplex.Splitting
