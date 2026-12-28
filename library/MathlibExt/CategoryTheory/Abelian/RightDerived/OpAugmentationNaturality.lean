/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Injective.OpDuality
meta import Lean.Elab.Tactic.Omega

/-!
# Naturality of opposite augmentations

The opposite of a coaugmentation square is an augmentation square
under the degree-zero single-complex comparison.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
universe v₁ u₁
open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

set_option backward.isDefEq.respectTransparency.types false in
/-- For an abelian category `C`, the identification of the opposite
of a nonnegative cochain complex concentrated at degree zero with the
chain complex concentrated at degree zero in `Cᵒᵖ` is natural in
every map `f : X → Y`. -/
theorem single₀OpIso_hom_naturality
    {C : Type u₁} [Category.{v₁} C] [Abelian C]
    {X Y : C} (f : X ⟶ Y) :
    (HomologicalComplex.opFunctor C (ComplexShape.up ℕ)).map
        ((CochainComplex.single₀ C).map f).op ≫ (single₀OpIso X).hom =
      (single₀OpIso Y).hom ≫ (ChainComplex.single₀ Cᵒᵖ).map f.op := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero =>
      change (((CochainComplex.single₀ C).map f).f 0).op ≫
          (single₀OpIso X).hom.f 0 =
        (single₀OpIso Y).hom.f 0 ≫ ((ChainComplex.single₀ Cᵒᵖ).map f.op).f 0
      rw [CochainComplex.single₀_map_f_zero, ChainComplex.single₀_map_f_zero,
        single₀OpIso_hom_f_zero, single₀OpIso_hom_f_zero]
      simp
  | succ n =>
      exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
        (Opposite.op X) (n + 1) (by omega)).eq_of_tgt _ _

set_option backward.isDefEq.respectTransparency.types false in
/-- In an abelian category `C`, let `ι : X[0] → I`, `κ : Y[0] → J`
be coaugmentations and `a : I → J` lie over `f : X → Y`, so
`ι ≫ a = f[0] ≫ κ`. Taking opposites gives the commutative
augmentation square for `aᵒᵖ : Jᵒᵖ → Iᵒᵖ` and `fᵒᵖ : Yᵒᵖ → Xᵒᵖ`,
using the degree-zero opposite-complex identifications. -/
theorem oppositeAcyclicAugmentationMap_comm
    {C : Type u₁} [Category.{v₁} C] [Abelian C]
    {X Y : C} {I J : CochainComplex C ℕ}
    (ι : (CochainComplex.single₀ C).obj X ⟶ I)
    (κ : (CochainComplex.single₀ C).obj Y ⟶ J)
    (f : X ⟶ Y) (a : I ⟶ J)
    (h : ι ≫ a = (CochainComplex.single₀ C).map f ≫ κ) :
    (HomologicalComplex.opFunctor C (ComplexShape.up ℕ)).map a.op ≫
        ((HomologicalComplex.opFunctor C (ComplexShape.up ℕ)).map ι.op ≫
          (single₀OpIso X).hom) =
      ((HomologicalComplex.opFunctor C (ComplexShape.up ℕ)).map κ.op ≫
        (single₀OpIso Y).hom) ≫ (ChainComplex.single₀ Cᵒᵖ).map f.op := by
  let O := HomologicalComplex.opFunctor C (ComplexShape.up ℕ)
  have ho : a.op ≫ ι.op = κ.op ≫ ((CochainComplex.single₀ C).map f).op :=
    congrArg Quiver.Hom.op h
  calc
    O.map a.op ≫ (O.map ι.op ≫ (single₀OpIso X).hom) =
        O.map (a.op ≫ ι.op) ≫ (single₀OpIso X).hom := by rw [O.map_comp, Category.assoc]
    _ = O.map (κ.op ≫ ((CochainComplex.single₀ C).map f).op) ≫
        (single₀OpIso X).hom := by rw [ho]
    _ = O.map κ.op ≫ (O.map ((CochainComplex.single₀ C).map f).op ≫
        (single₀OpIso X).hom) := by rw [O.map_comp, Category.assoc]
    _ = O.map κ.op ≫ ((single₀OpIso Y).hom ≫ (ChainComplex.single₀ Cᵒᵖ).map f.op) := by
      rw [single₀OpIso_hom_naturality f]
    _ = (O.map κ.op ≫ (single₀OpIso Y).hom) ≫
        (ChainComplex.single₀ Cᵒᵖ).map f.op := (Category.assoc _ _ _).symm

end CategoryTheory
