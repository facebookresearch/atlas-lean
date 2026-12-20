/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Orthogonality of coprime scalar supports

A map from an object annihilated by n to an object annihilated by m is killed by
both integer scalars. An explicit Bezout identity u*n+v*m=1 therefore forces the
map to vanish. The same calculation makes an object with both coprime
annihilators a zero object. These are consequences of original scalar data.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] {X Y : C}
variable (n m u v : ℤ)

/-- Original source and target annihilators force every map between the supports to vanish. -/
theorem hom_eq_zero_of_coprime_scalar_supports (f : X ⟶ Y)
    (hn : n • 𝟙 X = 0) (hm : m • 𝟙 Y = 0) (hbez : u * n + v * m = 1) : f = 0 := by
  have hnf : n • f = 0 := by
    have h := congrArg (fun a : X ⟶ X => a ≫ f) hn
    simpa only [Preadditive.zsmul_comp, Category.id_comp, Limits.zero_comp] using h
  have hmf : m • f = 0 := by
    have h := congrArg (fun a : Y ⟶ Y => f ≫ a) hm
    simpa only [Preadditive.comp_zsmul, Category.comp_id, Limits.comp_zero] using h
  have hf : (u * n + v * m) • f = 0 := by
    simp only [add_zsmul, mul_smul, hnf, hmf, smul_zero, add_zero]
  simpa only [hbez, one_zsmul] using hf

/-- Two original coprime scalar annihilators make the supported object zero. -/
theorem isZero_of_coprime_scalar_annihilators (hn : n • 𝟙 X = 0) (hm : m • 𝟙 X = 0)
    (hbez : u * n + v * m = 1) : IsZero X := by
  apply (IsZero.iff_id_eq_zero X).2
  exact hom_eq_zero_of_coprime_scalar_supports n m u v (𝟙 X) hn hm hbez

/-- A coefficient map between the two original supports has no residual nonzero value. -/
theorem hom_group_subsingleton_of_coprime_scalar_supports
    (hn : n • 𝟙 X = 0) (hm : m • 𝟙 Y = 0) (hbez : u * n + v * m = 1) :
    Subsingleton (X ⟶ Y) := by
  constructor
  intro f g
  rw [hom_eq_zero_of_coprime_scalar_supports n m u v f hn hm hbez,
    hom_eq_zero_of_coprime_scalar_supports n m u v g hn hm hbez]

end CategoryTheory.ShortComplex
