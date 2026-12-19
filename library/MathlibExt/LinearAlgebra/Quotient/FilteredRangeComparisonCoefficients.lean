/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeComparisonMaps
public import MathlibExt.LinearAlgebra.Quotient.FilteredStrictnessCoefficients

/-!
# Coefficient-natural filtered-range quotients

Primitive coefficient operators commuting with the original filtered map
induce maps of its native range-comparison cokernel and quotient chart.
Squares intertwining two such coefficient systems induce coefficient-linear
cokernel maps. No coefficient exactness, invertibility, or flatness is assumed.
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

/-- The actual range-comparison cokernel map of a primitive coefficient operator. -/
def filteredRangeCoefficientMap (b : B) :
    f.filteredRangeCokernel F G h ⟶ f.filteredRangeCokernel F G h :=
  (f.coefficientStrictnessSquare F G θM θN hθ hF hG b).filteredRangeCokernelMap h h

/-- The corresponding map in the quotient by the actual comparison image. -/
def filteredRangeQuotientCoefficientMap (b : B) :
    (f.range ⊓ G) ⧸ (f.filteredRangeComparison F G h).range →ₗ[R]
      (f.range ⊓ G) ⧸ (f.filteredRangeComparison F G h).range :=
  (f.coefficientStrictnessSquare F G θM θN hθ hF hG b).filteredRangeQuotientMap h h

/-- The native comparison projection retains the original coefficient action on the range. -/
@[reassoc]
theorem filteredRangeCoefficientMap_π (b : B) :
    cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G h)) ≫
        f.filteredRangeCoefficientMap F G θM θN hθ hF hG h b =
      ModuleCat.ofHom
          (f.coefficientStrictnessSquare F G θM θN hθ hF hG b).filteredRangeMap ≫
        cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G h)) :=
  (f.coefficientStrictnessSquare F G θM θN hθ hF hG b).filteredRangeCokernelMap_π h h

/-- The native quotient chart intertwines both actual coefficient maps. -/
@[reassoc]
theorem filteredRangeCokernelQuotientIso_coefficient (b : B) :
    f.filteredRangeCoefficientMap F G θM θN hθ hF hG h b ≫
        (f.filteredRangeCokernelQuotientIso F G h).hom =
      (f.filteredRangeCokernelQuotientIso F G h).hom ≫
        ModuleCat.ofHom (f.filteredRangeQuotientCoefficientMap F G θM θN hθ hF hG h b) :=
  f.filteredRangeCokernelQuotientIso_naturality F G
    (f.coefficientStrictnessSquare F G θM θN hθ hF hG b) h h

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
/-- An intertwining original square induces a coefficient-linear native cokernel map. -/
@[reassoc]
theorem filteredRangeCokernelMap_coefficient (b : B) :
    f.filteredRangeCoefficientMap F G θM θN hθ hF hG h b ≫
        S.filteredRangeCokernelMap h h' =
      S.filteredRangeCokernelMap h h' ≫
        f'.filteredRangeCoefficientMap F' G' θM' θN' hθ' hF' hG' h' b := by
  let U := f.coefficientStrictnessSquare F G θM θN hθ hF hG b
  let V := f'.coefficientStrictnessSquare F' G' θM' θN' hθ' hF' hG' b
  have hs : U.comp S = S.comp V := by
    apply StrictnessSquare.ext
    · change S.source.comp (θM b) = (θM' b).comp S.source
      exact hSM b
    · change S.target.comp (θN b) = (θN' b).comp S.target
      exact hSN b
  have hm := congrArg
    (fun Q : StrictnessSquare f F G f' F' G' => Q.filteredRangeCokernelMap h h') hs
  rw [StrictnessSquare.filteredRangeCokernelMap_comp,
    StrictnessSquare.filteredRangeCokernelMap_comp] at hm
  exact hm

end LinearMap
