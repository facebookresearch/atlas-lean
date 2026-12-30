/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import Mathlib.CategoryTheory.Preadditive.Opposite
public meta import Lean.Elab.Tactic.Omega

/-!
# Totalization of the integer coefficient and natural resolution directions

The total uses the sum of the coefficient degree and the natural resolution
index. The coefficient differential has sign one and the resolution
differential has the sign determined by the coefficient degree. In the
opposite of abelian groups the native total gives the corresponding
cochain product total after taking unop.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex HomologicalComplex₂

universe v

namespace CategoryTheory.ProjectiveResolution

local notation "cN" => ComplexShape.down ℕ
local notation "cZ" => ComplexShape.down ℤ

/-- The outer total has degree q + s, where q is the coefficient degree and
s is the total of the two nonnegative resolution degrees. -/
scoped instance integerNaturalTotalShape : TotalComplexShape cZ cN cZ where
  π i := i.1 + (i.2 : ℤ)
  ε₁ _ := 1
  ε₂ i := i.1.negOnePow
  rel₁ {q q'} hq s := by
    change q' + 1 = q at hq
    change (q' + (s : ℤ)) + 1 = q + (s : ℤ)
    omega
  rel₂ q {s s'} hs := by
    change s' + 1 = s at hs
    change (q + (s' : ℤ)) + 1 = q + (s : ℤ)
    omega
  ε₂_ε₁ := by
    intro q q' _ _ hq _
    change ((q' : ℤ) + 1 = q) at hq
    change (q.negOnePow * 1 = (-(1 : ℤˣ)) * q'.negOnePow)
    rw [← hq, Int.negOnePow_succ]
    simp

instance (L : HomologicalComplex₂ (AddCommGrpCat.{v}ᵒᵖ) cZ cN) : L.HasTotal cZ := by
  intro n
  infer_instance

/-- Take the native product total of the integer coefficient and natural resolution directions. -/
abbrev resolutionProductTotal (L : HomologicalComplex₂ (AddCommGrpCat.{v}ᵒᵖ) cZ cN) :
    CochainComplex AddCommGrpCat.{v} ℤ :=
  (L.total cZ).unop

end CategoryTheory.ProjectiveResolution
