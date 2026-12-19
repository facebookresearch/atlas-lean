/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.NativeHomologyComparisonComposition
public import MathlibExt.Algebra.Homology.ShortComplex.NativeHomologyFunctorComposition
public import MathlibExt.Algebra.Homology.CochainComplex.NativeConeCoefficientComposition
public import MathlibExt.Algebra.Homology.CochainComplex.NativeConeExactHomologyTransport

/-!
# Composition of the actual exact-coefficient cone homology readers

The existing exact cone reader first uses homology of the inverse native cone
comparison and then the native short-complex homology comparison. For successive
exact additive coefficients, this original-target reader is the second reader
followed by the second functor's image of the first reader. The proof combines
the native cone-comparison composition with the existing canonical short-complex law.

No cone, reader, comparison isomorphism, or six-term sequence is redefined here.
The named cone readers are the published `NativeConeSequence` inputs; the cone
comparison composition is the published `NativeConeSquare` input. Every degree
is an arbitrary integer and the abelian categories have independent worlds.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uC vC uD vD uE vE uB vB

namespace CochainComplex.NativeConeSequence

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex

attribute [local instance] exactConeHomologyTransport_isIso

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
  {I J : CochainComplex C ℤ}

/-- The inverse native cone comparison for `F ⋙ G` is the inverse comparison
for `G` on the actual `F`-image of `φ`, followed by the `G`-image of the inverse
comparison for `F`. Only additivity is needed for this chain-level equality.
It is the inverse of the published native forward composition law. -/
theorem nativeConeComparison_comp_inv (φ : I ⟶ J) :
    (mappingCone.mapHomologicalComplexIso φ (F ⋙ G)).inv =
      (mappingCone.mapHomologicalComplexIso
          ((F.mapHomologicalComplex (.up ℤ)).map φ) G).inv ≫
        (G.mapHomologicalComplex (.up ℤ)).map
          (mappingCone.mapHomologicalComplexIso φ F).inv := by
  have h : mappingCone.mapHomologicalComplexIso φ (F ⋙ G) =
      (G.mapHomologicalComplex (.up ℤ)).mapIso
          (mappingCone.mapHomologicalComplexIso φ F) ≪≫
        mappingCone.mapHomologicalComplexIso
          ((F.mapHomologicalComplex (.up ℤ)).map φ) G := by
    apply Iso.ext
    exact NativeConeSquare.coefficient_composition F G φ
  change (mappingCone.mapHomologicalComplexIso φ (F ⋙ G)).inv =
    ((G.mapHomologicalComplex (.up ℤ)).mapIso
        (mappingCone.mapHomologicalComplexIso φ F) ≪≫
      mappingCone.mapHomologicalComplexIso
        ((F.mapHomologicalComplex (.up ℤ)).map φ) G).inv
  exact congrArg Iso.inv h

/-- The native additive cone comparison for the identity coefficient is the
identity chain isomorphism of the actual original cone. The published forward
composition law makes its hom an invertible idempotent, which can be cancelled;
no identity-comparison data is supplied separately. -/
theorem nativeConeComparison_id (φ : I ⟶ J) :
    mappingCone.mapHomologicalComplexIso φ (𝟭 C) = Iso.refl (mappingCone φ) := by
  apply Iso.ext
  have h := NativeConeSquare.coefficient_composition (𝟭 C) (𝟭 C) φ
  change (mappingCone.mapHomologicalComplexIso φ (𝟭 C)).hom =
    (mappingCone.mapHomologicalComplexIso φ (𝟭 C)).hom ≫
      (mappingCone.mapHomologicalComplexIso φ (𝟭 C)).hom at h
  apply (cancel_epi (mappingCone.mapHomologicalComplexIso φ (𝟭 C)).hom).1
  simpa only [comp_id] using h.symm

/-- The actual original-target cone reader for the identity coefficient is the
identity on `Hⁿ(Cone φ)`. Both factors are the native identity comparisons:
homology of the identity cone map and the identity short-complex comparison. -/
@[reassoc]
theorem exactConeHomologyTransport_id (φ : I ⟶ J) (n : ℤ) :
    exactConeHomologyTransport (𝟭 C) φ n = 𝟙 ((mappingCone φ).homology n) := by
  simp only [exactConeHomologyTransport, nativeConeComparison_id, Iso.refl_inv,
    homologyMap_id, ShortComplex.NativeHomologyComposition.mapHomologyIso_id,
    Iso.refl_hom, id_comp]

section Exact

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- For successive exact additive coefficients, the actual original-target
cone reader is the second-stage reader followed by `G.map` of the first-stage
reader. The native inverse cone comparison and native homology comparison are
both retained, and no desired reader equality or homology model is an input. -/
@[reassoc]
theorem exactConeHomologyTransport_comp (φ : I ⟶ J) (n : ℤ) :
    exactConeHomologyTransport (F ⋙ G) φ n =
      exactConeHomologyTransport G ((F.mapHomologicalComplex (.up ℤ)).map φ) n ≫
        G.map (exactConeHomologyTransport F φ n) := by
  let u := (mappingCone.mapHomologicalComplexIso φ F).inv
  have h := ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor D (.up ℤ) n).map u) G
  change homologyMap ((G.mapHomologicalComplex (.up ℤ)).map u) n ≫
      ((((F.mapHomologicalComplex (.up ℤ)).obj (mappingCone φ)).sc n).
        mapHomologyIso G).hom =
    (((mappingCone ((F.mapHomologicalComplex (.up ℤ)).map φ)).sc n).
        mapHomologyIso G).hom ≫ G.map (homologyMap u n) at h
  dsimp only [exactConeHomologyTransport]
  rw [nativeConeComparison_comp_inv F G φ, homologyMap_comp,
    HomologicalComplex.NativeHomologyComposition.comparison_comp_hom
      (.up ℤ) F G (mappingCone φ) n, G.map_comp]
  simpa only [assoc] using congrArg
    (fun t => homologyMap
      (mappingCone.mapHomologicalComplexIso
        ((F.mapHomologicalComplex (.up ℤ)).map φ) G).inv n ≫
        t ≫ G.map (((mappingCone φ).sc n).mapHomologyIso F).hom) h

/-- The inverse original-target cone reader for two exact coefficients first
uses the `G`-image of the first inverse and then the second inverse. These are
the inverses of earned native readers; the local instances are obtained from
the published native reader-isomorphism theorem before this result type. -/
@[reassoc]
theorem exactConeHomologyTransport_comp_inv (φ : I ⟶ J) (n : ℤ) :
    (asIso (exactConeHomologyTransport (F ⋙ G) φ n)).inv =
      G.map (asIso (exactConeHomologyTransport F φ n)).inv ≫
        (asIso (exactConeHomologyTransport G
          ((F.mapHomologicalComplex (.up ℤ)).map φ) n)).inv := by
  have h : asIso (exactConeHomologyTransport (F ⋙ G) φ n) =
      asIso (exactConeHomologyTransport G
          ((F.mapHomologicalComplex (.up ℤ)).map φ) n) ≪≫
        G.mapIso (asIso (exactConeHomologyTransport F φ n)) := by
    apply Iso.ext
    exact exactConeHomologyTransport_comp F G φ n
  change (asIso (exactConeHomologyTransport (F ⋙ G) φ n)).inv =
    (asIso (exactConeHomologyTransport G
        ((F.mapHomologicalComplex (.up ℤ)).map φ) n) ≪≫
      G.mapIso (asIso (exactConeHomologyTransport F φ n))).inv
  exact congrArg Iso.inv h

end Exact

section ThreeStages

variable {B : Type uB} [Category.{vB} B] [Abelian B]
  (H : E ⥤ B) [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- Three exact additive coefficients read the same actual original cone
homology in three stages. The comparison for `H` is followed by its image of
the `G`-reader and then the `G ⋙ H`-image of the original `F`-reader. The cone
maps are those of the original `φ` and its two actual coefficient images. -/
@[reassoc]
theorem exactConeHomologyTransport_three (φ : I ⟶ J) (n : ℤ) :
    exactConeHomologyTransport ((F ⋙ G) ⋙ H) φ n =
      exactConeHomologyTransport H
          ((G.mapHomologicalComplex (.up ℤ)).map
            ((F.mapHomologicalComplex (.up ℤ)).map φ)) n ≫
        H.map (exactConeHomologyTransport G
          ((F.mapHomologicalComplex (.up ℤ)).map φ) n) ≫
            H.map (G.map (exactConeHomologyTransport F φ n)) := by
  simp only [exactConeHomologyTransport_comp F (G ⋙ H),
    exactConeHomologyTransport_comp G H, Functor.comp_map, assoc]

end ThreeStages

end CochainComplex.NativeConeSequence
