/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.EndpointPastingInterchange
public import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Homology and homotopy-category invariance under endpoint pasting

The explicit cofiber homotopy identifies the homology maps of the original
and pasted squares in every degree where the two cofibers have homology.
Horizontal interchange has the same invariance. These conclusions use the
native homotopy invariance of homology and the actual homotopy-category
quotient, without requiring an abelian coefficient category.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits Preadditive HomologicalComplex

universe u v

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {F G F' G' : ChainComplex C ℤ}
  (φ : F ⟶ G) (φ' : F' ⟶ G')
  [HasHomotopyCofiber φ] [HasHomotopyCofiber φ']
  {u₀ u₁ : F ⟶ F'} {v₀ v₁ : G ⟶ G'}
  (h : Homotopy (φ ≫ v₀) (u₀ ≫ φ'))
  (a : Homotopy u₀ u₁) (b : Homotopy v₀ v₁)

/-- The two constructed cofiber maps induce the same homology morphism. -/
lemma endpointPasting_homologyMap (n : ℤ)
    [(homotopyCofiber φ).HasHomology n] [(homotopyCofiber φ').HasHomology n] :
    homologyMap (homotopySquareMap φ φ' integerPredecessorWitness u₀ v₀ h) n =
      homologyMap (endpointPastedCofiberMap φ φ' h a b integerPredecessorWitness) n :=
  (endpointPastingCofiberHomotopy φ φ' h a b).homologyMap_eq n

/-- The computed correction differential induces zero on homology. -/
lemma endpointPastingNullMap_homologyMap (n : ℤ)
    [(homotopyCofiber φ).HasHomology n] [(homotopyCofiber φ').HasHomology n] :
    homologyMap (endpointPastingNullMap φ φ' a b) n = 0 := by
  have e := (Homotopy.nullHomotopy' (endpointPastingFamily φ φ' a b)).homologyMap_eq n
  simpa only [endpointPastingNullMap, homologyMap_zero] using e

/-- A homology class transported by either cofiber map has the same output. -/
lemma endpointPasting_homologyMap_class (n : ℤ)
    [(homotopyCofiber φ).HasHomology n] [(homotopyCofiber φ').HasHomology n]
    {A : C} (x : A ⟶ (homotopyCofiber φ).homology n) :
    x ≫ homologyMap (homotopySquareMap φ φ' integerPredecessorWitness u₀ v₀ h) n =
      x ≫ homologyMap (endpointPastedCofiberMap φ φ' h a b integerPredecessorWitness) n := by
  rw [endpointPasting_homologyMap]

/-- Any outgoing test of the two induced homology morphisms gives the same value. -/
lemma endpointPasting_homologyMap_observation (n : ℤ)
    [(homotopyCofiber φ).HasHomology n] [(homotopyCofiber φ').HasHomology n]
    {A : C} (q : (homotopyCofiber φ').homology n ⟶ A) :
    homologyMap (homotopySquareMap φ φ' integerPredecessorWitness u₀ v₀ h) n ≫ q =
      homologyMap (endpointPastedCofiberMap φ φ' h a b integerPredecessorWitness) n ≫ q := by
  rw [endpointPasting_homologyMap]

/-- Endpoint pasting preserves the actual morphism in the native homotopy category. -/
lemma endpointPasting_quotient_map :
    (HomotopyCategory.quotient C (ComplexShape.down ℤ)).map
        (homotopySquareMap φ φ' integerPredecessorWitness u₀ v₀ h) =
      (HomotopyCategory.quotient C (ComplexShape.down ℤ)).map
        (endpointPastedCofiberMap φ φ' h a b integerPredecessorWitness) :=
  HomotopyCategory.eq_of_homotopy _ _ (endpointPastingCofiberHomotopy φ φ' h a b)

/-- The explicit correction differential is zero in the homotopy category. -/
lemma endpointPastingNullMap_quotient_map :
    (HomotopyCategory.quotient C (ComplexShape.down ℤ)).map
      (endpointPastingNullMap φ φ' a b) = 0 := by
  have e := HomotopyCategory.eq_of_homotopy _ _
    (Homotopy.nullHomotopy' (endpointPastingFamily φ φ' a b))
  simpa only [endpointPastingNullMap, Functor.map_zero] using e

variable {F'' G'' : ChainComplex C ℤ} (φ'' : F'' ⟶ G'')
  [HasHomotopyCofiber φ'']
  {u'₀ u'₁ : F' ⟶ F''} {v'₀ v'₁ : G' ⟶ G''}
  (h' : Homotopy (φ' ≫ v'₀) (u'₀ ≫ φ''))
  (a' : Homotopy u'₀ u'₁) (b' : Homotopy v'₀ v'₁)

/-- Horizontal composition commutes with endpoint pasting on homology. -/
lemma endpointPastingHorizontal_homologyMap (n : ℤ)
    [(homotopyCofiber φ).HasHomology n] [(homotopyCofiber φ'').HasHomology n] :
    homologyMap
        (homotopySquareMap φ φ' integerPredecessorWitness u₀ v₀ h ≫
          homotopySquareMap φ' φ'' integerPredecessorWitness u'₀ v'₀ h') n =
      homologyMap
        (endpointPastedCofiberMap φ φ' h a b integerPredecessorWitness ≫
          endpointPastedCofiberMap φ' φ'' h' a' b' integerPredecessorWitness) n :=
  (endpointPastingHorizontalHomotopy φ φ' φ'' h h' a b a' b').homologyMap_eq n

/-- Interchange identifies the homology map of pasting the composite square
with the homology map of composing the two pasted squares. -/
lemma endpointPastingInterchange_homologyMap (n : ℤ)
    [(homotopyCofiber φ).HasHomology n] [(homotopyCofiber φ'').HasHomology n] :
    homologyMap
        (endpointPastedCofiberMap φ φ''
          (compositionSquareHomotopy φ φ' φ'' u₀ v₀ h u'₀ v'₀ h')
          (a.comp a') (b.comp b') integerPredecessorWitness) n =
      homologyMap
        (endpointPastedCofiberMap φ φ' h a b integerPredecessorWitness ≫
          endpointPastedCofiberMap φ' φ'' h' a' b' integerPredecessorWitness) n :=
  (endpointPastingInterchangeHomotopy φ φ' φ'' h h' a b a' b').homologyMap_eq n

/-- The secondary interchange correction disappears in the homotopy category,
although its specified matrix component can be nonzero. -/
lemma endpointPastingInterchange_quotient_map :
    (HomotopyCategory.quotient C (ComplexShape.down ℤ)).map
        (endpointPastedCofiberMap φ φ''
          (compositionSquareHomotopy φ φ' φ'' u₀ v₀ h u'₀ v'₀ h')
          (a.comp a') (b.comp b') integerPredecessorWitness) =
      (HomotopyCategory.quotient C (ComplexShape.down ℤ)).map
        (endpointPastedCofiberMap φ φ' h a b integerPredecessorWitness ≫
          endpointPastedCofiberMap φ' φ'' h' a' b' integerPredecessorWitness) :=
  HomotopyCategory.eq_of_homotopy _ _
    (endpointPastingInterchangeHomotopy φ φ' φ'' h h' a b a' b')

end HomologicalComplex.homotopyCofiber
