/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.WeakReverseSuccessiveSourceClassLifts
public import MathlibExtTest.Algebra.Homology.TorsionFourNativeHomologyCoefficientActions
public import MathlibExtTest.Algebra.Homology.UnboundedOriginalScalarModelMaps

/-!
# Original scalar source maps and noninvertible coefficient class lifts

Every integer scalar gives an actual source morphism of the original unbounded
P/P row. It commutes with the original Q reverse cochain map, so equality gives
the chain homotopy required by weak reverse-map class transport.

The native order-four tensor coefficient transformations act before these
original source maps. The resulting mixed class lifts retain the actual reverse
map, source scalar and coefficient order, without exactness or a desired
homology-action assumption.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.TorsionFourNativeCoefficientOperators

open CategoryTheory CategoryTheory.Category HomologicalComplex
open MathlibExtTest.UnboundedSplitContractingIntegerBlock

/-- An original integer scalar cochain operator commutes with every actual
full retained-module operator. Native preadditive scalar composition and the
original model section prove this source equation before coefficients or homology. -/
theorem fullScalarModel_original_operator_commutes (n : ℤ)
    (a : retainedModule ⟶ retainedModule) :
    fullScalarModel n ≫ fullOperatorMap a = fullOperatorMap a ≫ fullScalarModel n := by
  change fullOperatorMap (n • 𝟙 retainedModule) ≫ fullOperatorMap a =
    fullOperatorMap a ≫ fullOperatorMap (n • 𝟙 retainedModule)
  rw [← fullOperatorMap_comp, ← fullOperatorMap_comp]
  congr 1
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, Category.comp_id]

/-- The original scalar cochain operator gives an actual source endomorphism
of the original unbounded P/P row. All three components are the same original
full scalar map, with their native row squares proved by original operator commutation. -/
def scalarOriginalRowMap (n : ℤ) : fullUpperRow ⟶ fullUpperRow where
  τ₁ := fullScalarModel n
  τ₂ := fullScalarModel n
  τ₃ := fullScalarModel n
  comm₁₂ := fullScalarModel_original_operator_commutes n upperOperator
  comm₂₃ := fullScalarModel_original_operator_commutes n upperOperator

/-- The original scalar source map commutes with the actual Q reverse map.
Native equality homotopy supplies the original weak reverse square; no resulting
class-square or coefficient comparison is assumed as an input. -/
def scalarOriginalReverseHomotopy (n : ℤ) :
    Homotopy ((scalarOriginalRowMap n).τ₂ ≫ fullOperatorMap lowerOperator)
      (fullOperatorMap lowerOperator ≫ (scalarOriginalRowMap n).τ₁) :=
  Homotopy.ofEq (fullScalarModel_original_operator_commutes n lowerOperator)

/-- The actual order-four tensor coefficient carries an original kernel
class through the original scalar source map and Q reverse map in their source
order. The original reverse homotopy earns this native class equation in every
integer degree, with no exact tensor or preferred class lift. -/
theorem scalar_original_reverse_class_square (n i : ℤ)
    (x : ((G.mapHomologicalComplex (.up ℤ)).obj fullComplex).homology i) :
    homologyMap ((G.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap lowerOperator)) i
      (homologyMap ((G.mapHomologicalComplex (.up ℤ)).map (fullScalarModel n)) i x) =
    homologyMap ((G.mapHomologicalComplex (.up ℤ)).map (fullScalarModel n)) i
      (homologyMap ((G.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap lowerOperator)) i x) :=
  NativeHomotopyModels.weak_reverse_source_class_square fullUpperRow fullUpperRow
    (fullOperatorMap lowerOperator) (fullOperatorMap lowerOperator)
    (scalarOriginalRowMap n) (scalarOriginalReverseHomotopy n) G i x

/-- A noninvertible actual coefficient transformation acts before the
original scalar source map in the mixed Q class square. Native original source
and coefficient naturality earn the formula, without an assumed final homology
square or invertible coefficient component. -/
theorem scalar_mixed_reverse_class_square (τ : G ⟶ G) (n i : ℤ)
    (x : ((G.mapHomologicalComplex (.up ℤ)).obj fullComplex).homology i) :
    homologyMap ((G.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap lowerOperator)) i
      (homologyMap ((G.mapHomologicalComplex (.up ℤ)).map (fullScalarModel n)) i
        (homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app fullComplex) i x)) =
    homologyMap ((G.mapHomologicalComplex (.up ℤ)).map (fullScalarModel n)) i
      (homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app fullComplex) i
        (homologyMap ((G.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap lowerOperator)) i x)) :=
  NativeHomotopyModels.weak_reverse_mixed_coefficient_square fullUpperRow fullUpperRow
    (fullOperatorMap lowerOperator) (fullOperatorMap lowerOperator)
    (scalarOriginalRowMap n) (scalarOriginalReverseHomotopy n) G G i τ x

/-- Every actual kernel class has a concrete mixed scalar/coefficient
preimage under the original P homology map. The target original middle homotopy
and weak reverse source square provide the lift; coefficient components may be
the nonzero nilpotent order-four transformations. -/
theorem scalar_mixed_kernel_class_lift (τ : G ⟶ G) (n i : ℤ)
    (x : ((G.mapHomologicalComplex (.up ℤ)).obj fullComplex).homology i)
    (hx : homologyMap ((G.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap upperOperator)) i x = 0) :
    homologyMap ((G.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap upperOperator)) i
      (homologyMap ((G.mapHomologicalComplex (.up ℤ)).map (fullScalarModel n)) i
        (homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app fullComplex) i
          (homologyMap ((G.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap lowerOperator)) i x))) =
    homologyMap ((G.mapHomologicalComplex (.up ℤ)).map (fullScalarModel n)) i
      (homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app fullComplex) i x) :=
  NativeHomotopyModels.weak_reverse_mixed_kernel_class_lift fullUpperRow fullUpperRow
    (fullOperatorMap lowerOperator) (fullOperatorMap lowerOperator)
    (scalarOriginalRowMap n) (scalarOriginalReverseHomotopy n) G G i τ
    (fullOperatorMap lowerOperator) fullRowMiddleHomotopy x hx

/-- Two successive original scalar source maps retain their original order
in the actual Q reverse-class square. Both native weak source homotopies are
constructed from original cochain commutation, without a composed class-map
comparison or exact coefficient assumption. -/
theorem successive_scalar_reverse_class_square (m n i : ℤ)
    (x : ((G.mapHomologicalComplex (.up ℤ)).obj fullComplex).homology i) :
    homologyMap ((G.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap lowerOperator)) i
      (homologyMap ((G.mapHomologicalComplex (.up ℤ)).map (fullScalarModel n)) i
        (homologyMap ((G.mapHomologicalComplex (.up ℤ)).map (fullScalarModel m)) i x)) =
    homologyMap ((G.mapHomologicalComplex (.up ℤ)).map (fullScalarModel n)) i
      (homologyMap ((G.mapHomologicalComplex (.up ℤ)).map (fullScalarModel m)) i
        (homologyMap ((G.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap lowerOperator)) i x)) :=
  NativeHomotopyModels.successive_reverse_source_class_square fullUpperRow fullUpperRow fullUpperRow
    (fullOperatorMap lowerOperator) (fullOperatorMap lowerOperator) (fullOperatorMap lowerOperator)
    (scalarOriginalRowMap m) (scalarOriginalRowMap n)
    (scalarOriginalReverseHomotopy m) (scalarOriginalReverseHomotopy n) G i x

end MathlibExtTest.TorsionFourNativeCoefficientOperators
