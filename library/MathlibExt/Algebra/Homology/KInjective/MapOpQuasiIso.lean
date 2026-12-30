/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.Opposite

/-!
# Coefficient maps on opposite chain complexes with K-injective unops

An additive functor `F : C ⥤ D`, applied termwise through `F.op`, sends a quasi-isomorphism of
`ℤ`-indexed chain complexes in `Cᵒᵖ` to a quasi-isomorphism when both `unop` cochain complexes are
K-injective.
-/

@[expose] public section

open CategoryTheory HomologicalComplex

universe u₁ v₁ u₂ v₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- Let `F : C ⥤ D` be an additive functor and `f : K ⟶ L` a quasi-isomorphism of chain complexes
in `Cᵒᵖ`. If the cochain complexes `K.unop` and `L.unop` are K-injective, then applying `F.op` to
every term of `f` gives a quasi-isomorphism. -/
theorem map_quasiIso_op_of_unop_isKInjective (F : C ⥤ D) [F.Additive]
    {K L : ChainComplex Cᵒᵖ ℤ} [CochainComplex.IsKInjective (K.unop : CochainComplex C ℤ)]
    [CochainComplex.IsKInjective (L.unop : CochainComplex C ℤ)] (f : K ⟶ L) (hf : QuasiIso f) :
    QuasiIso ((F.op.mapHomologicalComplex (ComplexShape.down ℤ)).map f) := by
  let g : L.unop ⟶ K.unop :=
    (HomologicalComplex.unopFunctor C (ComplexShape.down ℤ)).map f.op
  have hg : QuasiIso g := (HomologicalComplex.quasiIso_unopFunctor_map_iff f).2 hf
  have he : homotopyEquivalences C (ComplexShape.up ℤ) g :=
    (CochainComplex.IsKInjective.quasiIso_iff g).mp hg
  have hF : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map g) :=
    homotopyEquivalences_le_quasiIso D (ComplexShape.up ℤ) _
      (F.homotopyEquivalences_mapHomologicalComplex_map g he)
  apply (HomologicalComplex.quasiIso_unopFunctor_map_iff
    ((F.op.mapHomologicalComplex (ComplexShape.down ℤ)).map f)).1
  change QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map g)
  exact hF

end CategoryTheory.Functor
