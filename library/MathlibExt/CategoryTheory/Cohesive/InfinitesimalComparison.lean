/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Adjunction.InfinitesimalComparison
public import MathlibExt.CategoryTheory.Cohesive.Basic

/-!
# Infinitesimal shape and flat compared with cohesive shape and flat

Let `C` and `R` carry cohesive adjoint strings over the same category `B`, with pieces, discrete
and global-sections functors `Π_C, Δ_C, Γ_C` and `Π_R, Δ_R, Γ_R`, and let `a : U ⊣ I` and
`b : I ⊣ V` with `U V : C ⥤ R` and `I : R ⥤ C`. For a pieces comparison `p : U ⋙ Π_R ≅ Π_C`,
`infinitesimalShapeToShape a p : U ⋙ I ⟶ Π_C ⋙ Δ_C` is a comparison from the monad of `a` to the
shape of `C` with `a.unit ≫ infinitesimalShapeToShape a p = (shape C B).η`, and
`flatToInfinitesimalFlat a b p : Γ_C ⋙ Δ_C ⟶ V ⋙ I` is a comparison from the flat of `C` to the
comonad of `b` with `flatToInfinitesimalFlat a b p ≫ b.counit = (flat C B).ε`.

They are the comparisons of `Adjunction.InfinitesimalComparison` for the adjunctions
`π₀ ⊣ disc` and `disc ⊣ Γ` of the two strings, the flat one along the canonical discrete
comparison `Δ_R ⋙ I ≅ Δ_C`; that general construction uses neither full faithfulness of the
discrete functors nor product preservation by the pieces functors.

This is the ordinary-category form of the comparisons in Schreiber, *Differential cohomology in
a cohesive infinity-topos*, arXiv:1310.7930v1, Definitions 3.5.1, 3.5.4 and 3.10.1 and
Proposition 3.10.3. There the identification of the cohesive rows comes from the uniqueness of
global-section geometric morphisms of infinity-toposes (Observation 3.5.3); here the categories
are ordinary categories and the pieces comparison is a hypothesis. No topos or
infinity-categorical structure is assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory Functor

universe vC vR vB uC uR uB

namespace CategoryTheory.Cohesive

variable {C : Type uC} [Category.{vC} C] {R : Type uR} [Category.{vR} R]
  {B : Type uB} [Category.{vB} B] [CohesiveStructure C B] [CohesiveStructure R B]
  {U V : C ⥤ R} {I : R ⥤ C}

/-- For `a : U ⊣ I` and a pieces comparison `p : U ⋙ Π_R ≅ Π_C` between the cohesive strings of
`R` and `C` over `B`, the comparison `U ⋙ I ⟶ Π_C ⋙ Δ_C` from the monad of `a` to the shape of
`C`: `Adjunction.InfinitesimalComparison.infinitesimalToShape a aR aA p` for the adjunctions
`aR : Π_R ⊣ Δ_R` and `aA : Π_C ⊣ Δ_C` (`CohesiveStructure.π₀DiscAdj`). -/
abbrev infinitesimalShapeToShape (a : U ⊣ I)
    (p : U ⋙ CohesiveStructure.π₀ (C := R) (D := B) ≅ CohesiveStructure.π₀ (C := C) (D := B)) :
    a.toMonad.toFunctor ⟶ (shape C B).toFunctor :=
  Adjunction.InfinitesimalComparison.infinitesimalToShape a
    (CohesiveStructure.π₀DiscAdj (C := R) (D := B)) (CohesiveStructure.π₀DiscAdj (C := C) (D := B))
    p

/-- The shape unit of `C` factors through the unit of `a : U ⊣ I`:
`a.toMonad.η ≫ infinitesimalShapeToShape a p = (shape C B).η`. -/
@[reassoc (attr := simp)]
theorem unit_infinitesimalShapeToShape (a : U ⊣ I)
    (p : U ⋙ CohesiveStructure.π₀ (C := R) (D := B) ≅ CohesiveStructure.π₀ (C := C) (D := B)) :
    a.toMonad.η ≫ infinitesimalShapeToShape a p = (shape C B).η :=
  Adjunction.InfinitesimalComparison.unit_infinitesimalToShape a _ _ p

/-- For `a : U ⊣ I`, `b : I ⊣ V` and a pieces comparison `p : U ⋙ Π_R ≅ Π_C`, the comparison
`Γ_C ⋙ Δ_C ⟶ V ⋙ I` from the flat of `C` to the comonad of `b`:
`Adjunction.InfinitesimalComparison.flatToInfinitesimal b bR bA δ` for the adjunctions
`bR : Δ_R ⊣ Γ_R` and `bA : Δ_C ⊣ Γ_C` (`CohesiveStructure.discΓAdj`) and the discrete comparison
`δ = Adjunction.InfinitesimalComparison.discreteComparison a aR aA p : Δ_R ⋙ I ≅ Δ_C`. -/
abbrev flatToInfinitesimalFlat (a : U ⊣ I) (b : I ⊣ V)
    (p : U ⋙ CohesiveStructure.π₀ (C := R) (D := B) ≅ CohesiveStructure.π₀ (C := C) (D := B)) :
    (flat C B).toFunctor ⟶ b.toComonad.toFunctor :=
  Adjunction.InfinitesimalComparison.flatToInfinitesimal b
    (CohesiveStructure.discΓAdj (C := R) (D := B)) (CohesiveStructure.discΓAdj (C := C) (D := B))
    (Adjunction.InfinitesimalComparison.discreteComparison a
      (CohesiveStructure.π₀DiscAdj (C := R) (D := B))
      (CohesiveStructure.π₀DiscAdj (C := C) (D := B)) p)

/-- The flat counit of `C` factors through the counit of `b : I ⊣ V`:
`flatToInfinitesimalFlat a b p ≫ b.toComonad.ε = (flat C B).ε`. -/
@[reassoc (attr := simp)]
theorem flatToInfinitesimalFlat_comp_counit (a : U ⊣ I) (b : I ⊣ V)
    (p : U ⋙ CohesiveStructure.π₀ (C := R) (D := B) ≅ CohesiveStructure.π₀ (C := C) (D := B)) :
    flatToInfinitesimalFlat a b p ≫ b.toComonad.ε = (flat C B).ε :=
  Adjunction.InfinitesimalComparison.flatToInfinitesimal_comp_counit b _ _ _

end CategoryTheory.Cohesive
