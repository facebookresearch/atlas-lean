/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeEtaleCoefficientSourceModels
import all MathlibExt.CategoryTheory.DGSourceMore.DGSimplicial

/-!
# The ordinary functor to the simplicial category of étale coefficient complexes

A lax monoidal functor sends a point of an enriched Hom to a point of the transported Hom
by precomposition with its unit. Apply this to the opposite DG category and then undo the
opposite on ordinary morphisms. This uses no symmetry assumption on the Dold–Kan tensorator.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.MonoidalCategory

namespace MathlibExt.AlgebraicGeometry.NativeEtaleCoefficientSourceModels

open _root_.AlgebraicGeometry GeneralEtaleCoefficientModels GeneralEtaleDerivedEnhancements
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts

private noncomputable def mapUnitPoints {V W : Type*} [Category* V] [MonoidalCategory V]
    [Category* W] [MonoidalCategory W] (T : V ⥤ W) [T.LaxMonoidal]
    (C : Type*) [Category* C] [EnrichedOrdinaryCategory V C] :
    C ⥤ ForgetEnrichment W (TransportEnrichment T C) where
  obj X := ForgetEnrichment.of W (C := TransportEnrichment T C) X
  map f := ForgetEnrichment.homOf W (Functor.LaxMonoidal.ε T ≫ T.map (eHomEquiv V f))
  map_id X := by
    rw [eHomEquiv_id]
    exact ForgetEnrichment.homOf_eId W (C := TransportEnrichment T C) X
  map_comp f g := by
    rw [← ForgetEnrichment.homOf_comp]
    congr 1
    rw [eHomEquiv_comp, T.map_comp, T.map_comp, TransportEnrichment.eComp_eq,
      ← tensorHom_comp_tensorHom_assoc, Functor.LaxMonoidal.μ_natural_assoc,
      Functor.LaxMonoidal.ε_tensorHom_comp_μ_assoc, ← leftUnitor_inv_naturality_assoc,
      Iso.inv_hom_id_assoc]

public noncomputable section

/-- The actual native unit/cochain maps assemble into the whole ordinary source functor. -/
def native_coefficient_simplicial_functor (Λ : Type) [Ring Λ] (X : Scheme.{0})
    (N : CoefficientDGOrdinarySource Λ X) : CoefficientSimplicialFunctorSource Λ X N := by
  letI := N.ordinary
  let T := cochainToSSet LargeInt
  let C := CoefficientComplexes Λ X
  let F := (mapUnitPoints T Cᵒᵖ).rightOp ⋙
    forgetEnrichmentOppositeEquivalence.inverse SSet.{1} (TransportEnrichment T Cᵒᵖ)
  refine
    { functor :=
        { obj := sourceObject Λ X N
          map := sourceMorphism Λ X N
          map_id := fun A => F.map_id A
          map_comp := fun f g => F.map_comp f g }
      objects := fun _ => rfl
      maps := fun f => by simp }

end

end MathlibExt.AlgebraicGeometry.NativeEtaleCoefficientSourceModels
