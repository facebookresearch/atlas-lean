/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeComparisonFamilyMaps
public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeCoefficientRepresentation
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Coefficient actions on filtered-range diagrams

Primitive coefficient operators preserving every filtration stage act
naturally on the native range-comparison cokernel diagram. The existing
pointwise coefficient representations supply a ring representation in
the endomorphisms of this diagram. Original range projections intertwine
the actions, with multiplication in the original coefficient order.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uB uM uI

namespace LinearMap

variable {R : Type uR} [Ring R] {B : Type uB} [Ring B]
  {M N : Type uM} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  (f : M →ₗ[R] N) {I : Type uI} [Preorder I]
  (F : I → Submodule R M) (G : I → Submodule R N)
  (hF : Monotone F) (hG : Monotone G) (h : ∀ i, F i ≤ (G i).comap f)
  (θM : B →+* Module.End R M) (θN : B →+* Module.End R N)
  (hθ : ∀ b, f.comp (θM b) = (θN b).comp f)
  (hFI : ∀ b i, F i ≤ (F i).comap (θM b))
  (hGI : ∀ b i, G i ≤ (G i).comap (θN b))

/-- A primitive coefficient operator acts naturally on the original range diagram. -/
def filteredRangeCoefficientRangeNatTrans (b : B) :
    f.filteredRangeDiagram G hG ⟶ f.filteredRangeDiagram G hG :=
  f.filteredRangeFamilyNatTrans f F G F G hG hG (θM b) (θN b) (hθ b)
    (hFI b) (hGI b)

/-- A primitive coefficient operator acts naturally on the native cokernel diagram. -/
def filteredRangeCoefficientCokernelNatTrans (b : B) :
    f.filteredRangeCokernelDiagram F G hF hG h ⟶
      f.filteredRangeCokernelDiagram F G hF hG h :=
  f.filteredRangeCokernelFamilyNatTrans f F G F G hF hG hF hG h h
    (θM b) (θN b) (hθ b) (hFI b) (hGI b)

/-- The diagram action has the original native coefficient map at each index. -/
theorem filteredRangeCoefficientCokernelNatTrans_app (b : B) (i : I) :
    (f.filteredRangeCoefficientCokernelNatTrans F G hF hG h θM θN hθ hFI hGI b).app i =
      f.filteredRangeCoefficientMap (F i) (G i) θM θN hθ
        (fun b => hFI b i) (fun b => hGI b i) (h i) b := rfl

/-- The primitive coefficient ring acts on the whole native filtered-range cokernel diagram. -/
def filteredRangeCoefficientDiagramRepresentation :
    B →+* End (f.filteredRangeCokernelDiagram F G hF hG h) where
  toFun b := f.filteredRangeCoefficientCokernelNatTrans F G hF hG h θM θN hθ hFI hGI b
  map_zero' := by
    apply NatTrans.ext
    funext i
    apply ModuleCat.hom_ext
    exact (f.filteredRangeCoefficientRepresentation (F i) (G i) θM θN hθ
      (fun b => hFI b i) (fun b => hGI b i) (h i)).map_zero
  map_one' := by
    apply NatTrans.ext
    funext i
    apply ModuleCat.hom_ext
    exact (f.filteredRangeCoefficientRepresentation (F i) (G i) θM θN hθ
      (fun b => hFI b i) (fun b => hGI b i) (h i)).map_one
  map_add' a b := by
    apply NatTrans.ext
    funext i
    apply ModuleCat.hom_ext
    exact (f.filteredRangeCoefficientRepresentation (F i) (G i) θM θN hθ
      (fun b => hFI b i) (fun b => hGI b i) (h i)).map_add a b
  map_mul' a b := by
    apply NatTrans.ext
    funext i
    apply ModuleCat.hom_ext
    exact (f.filteredRangeCoefficientRepresentation (F i) (G i) θM θN hθ
      (fun b => hFI b i) (fun b => hGI b i) (h i)).map_mul a b

/-- Evaluation of the diagram representation is the original pointwise ring representation. -/
theorem filteredRangeCoefficientDiagramRepresentation_app (b : B) (i : I) :
    (f.filteredRangeCoefficientDiagramRepresentation F G hF hG h θM θN hθ hFI hGI b).
        app i =
      ModuleCat.ofHom (f.filteredRangeCoefficientRepresentation (F i) (G i) θM θN hθ
        (fun b => hFI b i) (fun b => hGI b i) (h i) b) := rfl

/-- The original range projections intertwine the natural coefficient actions. -/
theorem filteredRangeCoefficientNatTrans_projection (b : B) :
    f.filteredRangeCoefficientRangeNatTrans F G hG θM θN hθ hFI hGI b ≫
        f.filteredRangeProjectionNatTrans F G hF hG h =
      f.filteredRangeProjectionNatTrans F G hF hG h ≫
        f.filteredRangeCoefficientCokernelNatTrans F G hF hG h θM θN hθ hFI hGI b :=
  f.filteredRangeFamilyNatTrans_projection f F G F G hF hG hF hG h h
    (θM b) (θN b) (hθ b) (hFI b) (hGI b)

/-- Filtration refinement maps preserve the original coefficient action at both endpoints. -/
theorem filteredRangeCoefficientDiagramRepresentation_naturality
    {i j : I} (a : i ⟶ j) (b : B) :
    (f.filteredRangeCokernelDiagram F G hF hG h).map a ≫
        (f.filteredRangeCoefficientDiagramRepresentation F G hF hG h θM θN hθ hFI hGI b).
          app j =
      (f.filteredRangeCoefficientDiagramRepresentation F G hF hG h θM θN hθ hFI hGI b).
          app i ≫ (f.filteredRangeCokernelDiagram F G hF hG h).map a :=
  (f.filteredRangeCoefficientCokernelNatTrans F G hF hG h θM θN hθ hFI hGI b).naturality a

end LinearMap
