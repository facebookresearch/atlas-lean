/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeComparisonCoefficients
public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeComparisonElements

/-!
# Coefficient representations on the native range-comparison cokernel

The primitive coefficient ring acts through the actual native cokernel
maps. Addition and multiplication follow from the original coefficient
operators and the square functoriality. Multiplication keeps its original
order for arbitrary, possibly noncommutative, coefficient rings.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uB uM

namespace LinearMap

variable {R : Type uR} [Ring R] {B : Type uB} [Ring B]
  {M N : Type uM} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  (f : M →ₗ[R] N) (F : Submodule R M) (G : Submodule R N)
  (θM : B →+* Module.End R M) (θN : B →+* Module.End R N)
  (hθ : ∀ b, f.comp (θM b) = (θN b).comp f)
  (hF : ∀ b, F ≤ F.comap (θM b)) (hG : ∀ b, G ≤ G.comap (θN b))
  (h : F ≤ G.comap f)

/-- The primitive coefficient ring acts on the chosen native range-comparison cokernel. -/
def filteredRangeCoefficientRepresentation :
    B →+* Module.End R (f.filteredRangeCokernel F G h) where
  toFun b := (f.filteredRangeCoefficientMap F G θM θN hθ hF hG h b).hom
  map_zero' := by
    have hs : f.coefficientStrictnessSquare F G θM θN hθ hF hG 0 =
        StrictnessSquare.zero f F G f F G := by
      apply StrictnessSquare.ext
      · change θM 0 = 0
        exact θM.map_zero
      · change θN 0 = 0
        exact θN.map_zero
    have hm : f.filteredRangeCoefficientMap F G θM θN hθ hF hG h 0 = 0 := by
      unfold filteredRangeCoefficientMap
      rw [hs, StrictnessSquare.filteredRangeCokernelMap_zero]
    exact congrArg (fun t => t.hom) hm
  map_one' := by
    have hs : f.coefficientStrictnessSquare F G θM θN hθ hF hG 1 =
        StrictnessSquare.identity f F G := by
      apply StrictnessSquare.ext
      · change θM 1 = 1
        exact θM.map_one
      · change θN 1 = 1
        exact θN.map_one
    have hm : f.filteredRangeCoefficientMap F G θM θN hθ hF hG h 1 = 𝟙 _ := by
      unfold filteredRangeCoefficientMap
      rw [hs, StrictnessSquare.filteredRangeCokernelMap_identity]
    exact congrArg (fun t => t.hom) hm
  map_add' a b := by
    have hs : f.coefficientStrictnessSquare F G θM θN hθ hF hG (a + b) =
        (f.coefficientStrictnessSquare F G θM θN hθ hF hG a).add
          (f.coefficientStrictnessSquare F G θM θN hθ hF hG b) := by
      apply StrictnessSquare.ext
      · change θM (a + b) = θM a + θM b
        exact θM.map_add a b
      · change θN (a + b) = θN a + θN b
        exact θN.map_add a b
    have hm : f.filteredRangeCoefficientMap F G θM θN hθ hF hG h (a + b) =
        f.filteredRangeCoefficientMap F G θM θN hθ hF hG h a +
          f.filteredRangeCoefficientMap F G θM θN hθ hF hG h b := by
      unfold filteredRangeCoefficientMap
      rw [hs, StrictnessSquare.filteredRangeCokernelMap_add]
    exact congrArg (fun t => t.hom) hm
  map_mul' a b := by
    have hs : f.coefficientStrictnessSquare F G θM θN hθ hF hG (a * b) =
        (f.coefficientStrictnessSquare F G θM θN hθ hF hG b).comp
          (f.coefficientStrictnessSquare F G θM θN hθ hF hG a) := by
      apply StrictnessSquare.ext
      · change θM (a * b) = θM a * θM b
        exact θM.map_mul a b
      · change θN (a * b) = θN a * θN b
        exact θN.map_mul a b
    have hm : f.filteredRangeCoefficientMap F G θM θN hθ hF hG h (a * b) =
        f.filteredRangeCoefficientMap F G θM θN hθ hF hG h b ≫
          f.filteredRangeCoefficientMap F G θM θN hθ hF hG h a := by
      unfold filteredRangeCoefficientMap
      rw [hs, StrictnessSquare.filteredRangeCokernelMap_comp]
    exact congrArg (fun t => t.hom) hm

/-- The representation retains the primitive coefficient action on every range representative. -/
theorem filteredRangeCoefficientRepresentation_apply_π
    (b : B) (y : f.range ⊓ G) :
    f.filteredRangeCoefficientRepresentation F G θM θN hθ hF hG h b
        (cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G h)) y) =
      cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G h))
        ((f.coefficientStrictnessSquare F G θM θN hθ hF hG b).filteredRangeMap y) :=
  f.filteredRangeCokernelMap_apply_π F G h
    (f.coefficientStrictnessSquare F G θM θN hθ hF hG b) h y

variable {M' N' : Type uM} [AddCommGroup M'] [AddCommGroup N']
  [Module R M'] [Module R N']
  (f' : M' →ₗ[R] N') (F' : Submodule R M') (G' : Submodule R N')
  (θM' : B →+* Module.End R M') (θN' : B →+* Module.End R N')
  (hθ' : ∀ b, f'.comp (θM' b) = (θN' b).comp f')
  (hF' : ∀ b, F' ≤ F'.comap (θM' b)) (hG' : ∀ b, G' ≤ G'.comap (θN' b))
  (h' : F' ≤ G'.comap f') (S : StrictnessSquare f F G f' F' G')
  (hSM : ∀ b, S.source.comp (θM b) = (θM' b).comp S.source)
  (hSN : ∀ b, S.target.comp (θN b) = (θN' b).comp S.target)

include hSM hSN in
/-- Original coefficient-intertwining squares intertwine both native ring representations. -/
theorem filteredRangeCoefficientRepresentation_naturality (b : B) :
    (S.filteredRangeCokernelMap h h').hom.comp
        (f.filteredRangeCoefficientRepresentation F G θM θN hθ hF hG h b) =
      (f'.filteredRangeCoefficientRepresentation F' G' θM' θN' hθ' hF' hG' h' b).comp
        (S.filteredRangeCokernelMap h h').hom := by
  exact congrArg (fun t => t.hom)
    (f.filteredRangeCokernelMap_coefficient F G θM θN hθ hF hG h
      f' F' G' θM' θN' hθ' hF' hG' h' S hSM hSN b)

end LinearMap
