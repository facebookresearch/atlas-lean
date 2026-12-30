/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.FirstQuadrantTotalQuasiIso
public import MathlibExt.Algebra.Homology.BicomplexTotalAugmentation
public import MathlibExt.Algebra.Homology.TotalComplexDownNat
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products

/-!
# Column resolutions and native Nat product totals

For a homological Nat×Nat bicomplex, the existing columnwise quasi-isomorphism
criterion applies to its genuine finite-diagonal total. Composing the total map
with the native componentwise-single comparison gives the total augmentation.

For a bicomplex in the opposite category, unop of this same native total is a
cochain product total. Its terms are finite products over p+q=n. Injective cells
therefore give injective total terms. Zero extension from Nat to Int is bounded
below by zero, so the native bounded-below K-injective criterion applies without
an upper term bound.
-/

@[expose] public noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]

section NativeAugmentation

variable {B : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}
variable {L : ChainComplex C ℕ}

/-- A column resolution computes the native total augmentation. -/
theorem quasiIso_totalAugmentationDownNat_of_columns
    (a : B ⟶ singleMapBicomplexFunctorDownNat.obj L)
    (ha : ∀ p : ℕ, QuasiIso (a.f p)) :
    QuasiIso (totalAugmentationDownNat a) := by
  letI : QuasiIso (total.map a (ComplexShape.down ℕ)) :=
    quasiIso_totalMap_of_objwise_firstQuadrant a ha
  dsimp only [totalAugmentationDownNat]
  infer_instance

end NativeAugmentation

variable (C) in
/-- Unop of the native homological total, viewed as a cochain product total. -/
abbrev natOppositeTotalFunctor :
    (HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ))ᵒᵖ ⥤
      CochainComplex C ℕ :=
  (totalFunctor Cᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ)).op ⋙
    HomologicalComplex.unopFunctor C (ComplexShape.down ℕ)

variable (B : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ))

/-- The actual native total in Cᵒᵖ followed by the native unop functor. -/
abbrev natOppositeTotal : CochainComplex C ℕ :=
  (natOppositeTotalFunctor C).obj (op B)

variable {B B' B'' : HomologicalComplex₂ Cᵒᵖ
  (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

/-- The contravariant cochain map induced by an actual bicomplex map. -/
abbrev natOppositeTotalMap (f : B ⟶ B') :
    natOppositeTotal B' ⟶ natOppositeTotal B :=
  (natOppositeTotalFunctor C).map f.op

@[simp]
theorem natOppositeTotalMap_id :
    natOppositeTotalMap (𝟙 B) = 𝟙 (natOppositeTotal B) := by
  simp only [natOppositeTotalMap, op_id]
  exact CategoryTheory.Functor.map_id (natOppositeTotalFunctor C) (op B)

@[simp]
theorem natOppositeTotalMap_comp (f : B ⟶ B') (g : B' ⟶ B'') :
    natOppositeTotalMap (f ≫ g) =
      natOppositeTotalMap g ≫ natOppositeTotalMap f := by
  simp only [natOppositeTotalMap, op_comp, Functor.map_comp]

/-- The existing finite-diagonal total criterion also computes its native unop map. -/
theorem quasiIso_natOppositeTotalMap_of_columns
    (f : B ⟶ B') (hf : ∀ p : ℕ, QuasiIso (f.f p)) :
    QuasiIso (natOppositeTotalMap f) := by
  change QuasiIso ((HomologicalComplex.unopFunctor C (ComplexShape.down ℕ)).map
    (total.map f (ComplexShape.down ℕ)).op)
  exact (HomologicalComplex.quasiIso_unopFunctor_map_iff _).2
    (quasiIso_totalMap_of_objwise_firstQuadrant f hf)

variable (B)

/-- The native total term is the finite product over its actual Nat antidiagonal. -/
abbrev natOppositeTotalXProductIso (n : ℕ) :
    (natOppositeTotal B).X n ≅
      ∏ᶜ (fun pq : TotalFiber (ComplexShape.down ℕ) (ComplexShape.down ℕ)
        (ComplexShape.down ℕ) n => unop ((B.X pq.val.1).X pq.val.2)) :=
  (opProductIsoCoproduct (fun pq : TotalFiber (ComplexShape.down ℕ)
    (ComplexShape.down ℕ) (ComplexShape.down ℕ) n =>
      unop ((B.X pq.val.1).X pq.val.2))).unop

/-- A native product-total term is injective when its own diagonal cells are injective. -/
theorem natOppositeTotal_X_injective (n : ℕ)
    (h : ∀ pq : TotalFiber (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) n, Injective (unop ((B.X pq.val.1).X pq.val.2))) :
    Injective ((natOppositeTotal B).X n) := by
  let F : TotalFiber (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) n → C :=
    fun pq => unop ((B.X pq.val.1).X pq.val.2)
  letI : ∀ pq, Injective (F pq) := h
  have hp : Injective (∏ᶜ F) := by
    infer_instance
  exact Injective.of_iso (natOppositeTotalXProductIso B n).symm hp

/-- The natural zero extension of an injective Nat product total is K-injective. -/
theorem isKInjective_natOppositeTotal_extend
    [∀ p q : ℕ, Injective (unop ((B.X p).X q))] :
    CochainComplex.IsKInjective ((natOppositeTotal B).extend ComplexShape.embeddingUpNat) := by
  let : ∀ n, Injective ((natOppositeTotal B).X n) :=
    fun n => natOppositeTotal_X_injective B n (fun _ => inferInstance)
  exact CochainComplex.isKInjective_of_injective
    ((natOppositeTotal B).extend ComplexShape.embeddingUpNat) 0

section OppositeAugmentation

variable {B} {L : ChainComplex Cᵒᵖ ℕ}

/-- The native total augmentation in the opposite category gives a cochain augmentation. -/
abbrev natOppositeTotalAugmentation
    (a : B ⟶ singleMapBicomplexFunctorDownNat.obj L) :
    L.unop ⟶ natOppositeTotal B :=
  (HomologicalComplex.unopFunctor C (ComplexShape.down ℕ)).map
    (totalAugmentationDownNat a).op

/-- Column quasi-isomorphisms give a quasi-isomorphism on the actual cochain augmentation. -/
theorem quasiIso_natOppositeTotalAugmentation_of_columns
    (a : B ⟶ singleMapBicomplexFunctorDownNat.obj L)
    (ha : ∀ p : ℕ, QuasiIso (a.f p)) :
    QuasiIso (natOppositeTotalAugmentation a) := by
  exact (HomologicalComplex.quasiIso_unopFunctor_map_iff _).2
    (quasiIso_totalAugmentationDownNat_of_columns a ha)

/-- Zero extension preserves the column-resolution augmentation quasi-isomorphism. -/
theorem quasiIso_natOppositeTotalAugmentation_extend
    (a : B ⟶ singleMapBicomplexFunctorDownNat.obj L)
    (ha : ∀ p : ℕ, QuasiIso (a.f p)) :
    QuasiIso (HomologicalComplex.extendMap (natOppositeTotalAugmentation a)
      ComplexShape.embeddingUpNat) :=
  (HomologicalComplex.quasiIso_extendMap_iff _ _).2
    (quasiIso_natOppositeTotalAugmentation_of_columns a ha)

end OppositeAugmentation

section CochainColumnResolution

variable {B}

/-- The native unop counit identifies the original Nat complex in a column resolution. -/
abbrev natCochainColumnResolutionAugmentation (A : CochainComplex C ℕ)
    (a : B ⟶ singleMapBicomplexFunctorDownNat.obj
      (HomologicalComplex.opSymm (c := ComplexShape.down ℕ) A)) :
    A ⟶ natOppositeTotal B :=
  ((HomologicalComplex.unopEquivalence C (ComplexShape.down ℕ)).counitIso.app A).inv ≫
    natOppositeTotalAugmentation a

/-- Column resolutions compute the actual product-total augmentation of a Nat complex. -/
theorem quasiIso_natCochainColumnResolutionAugmentation (A : CochainComplex C ℕ)
    (a : B ⟶ singleMapBicomplexFunctorDownNat.obj
      (HomologicalComplex.opSymm (c := ComplexShape.down ℕ) A))
    (ha : ∀ p : ℕ, QuasiIso (a.f p)) :
    QuasiIso (natCochainColumnResolutionAugmentation A a) := by
  let L : ChainComplex Cᵒᵖ ℕ :=
    HomologicalComplex.opSymm (c := ComplexShape.down ℕ) A
  let e : L.unop ≅ A :=
    (HomologicalComplex.unopEquivalence C (ComplexShape.down ℕ)).counitIso.app A
  let u : L.unop ⟶ natOppositeTotal B := natOppositeTotalAugmentation a
  let counit : A ⟶ L.unop := e.inv
  have hIso : IsIso counit := CategoryTheory.Iso.isIso_inv e
  have hCounit : QuasiIso counit :=
    @quasiIso_of_isIso ℕ C _ _ (.up ℕ) A L.unop counit hIso _ _
  have hAug : QuasiIso u := quasiIso_natOppositeTotalAugmentation_of_columns a ha
  change QuasiIso (counit ≫ u)
  exact @quasiIso_comp ℕ C _ _ (.up ℕ) A L.unop (natOppositeTotal B)
    counit u _ _ _ hCounit hAug

/-- Injective column cells give a bounded-below K-injective product-total model. -/
theorem natCochainColumnResolution_isKInjective_model (A : CochainComplex C ℕ)
    (a : B ⟶ singleMapBicomplexFunctorDownNat.obj
      (HomologicalComplex.opSymm (c := ComplexShape.down ℕ) A))
    (ha : ∀ p : ℕ, QuasiIso (a.f p))
    [∀ p q : ℕ, Injective (unop ((B.X p).X q))] :
    QuasiIso (HomologicalComplex.extendMap
      (natCochainColumnResolutionAugmentation A a) ComplexShape.embeddingUpNat) ∧
      CochainComplex.IsKInjective ((natOppositeTotal B).extend ComplexShape.embeddingUpNat) := by
  constructor
  · exact (HomologicalComplex.quasiIso_extendMap_iff _ _).2
      (quasiIso_natCochainColumnResolutionAugmentation A a ha)
  · exact isKInjective_natOppositeTotal_extend B

end CochainColumnResolution

/-- The native total of a componentwise-single bicomplex still computes its original complex. -/
abbrev natOppositeTotalSingleIso (L : ChainComplex Cᵒᵖ ℕ) :
    natOppositeTotal (singleMapBicomplexFunctorDownNat.obj L) ≅ L.unop :=
  (HomologicalComplex.unopFunctor C (ComplexShape.down ℕ)).mapIso
    (single₀MapTotalIso L).symm.op

end HomologicalComplex₂

end
