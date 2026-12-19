/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.NativeExactConeReaderComposition
public import MathlibExt.Algebra.Homology.CochainComplex.NativeConeSixTermExactTransport

/-!
# Composition of the published original cone six-term comparisons

The published `exactConeSixTermTransportIso` compares the actual native cone
six-term sequence with the image of the original sequence under an exact
additive coefficient. Its composition under two or three coefficients is
determined by the native homology comparison at the four endpoint terms and
the actual original-target cone reader at the two cone terms.

This file proves equalities of those existing isomorphisms. It constructs no
sequence, cone, or comparison factory and does not replace any connecting map.
The native negative third map and the original degrees `n` and `n + 1` remain
inside the published six-term objects. The only new facts are their coherent
coefficient-composition and component readout laws.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uC vC uD vD uE vE uB vB

namespace CochainComplex.NativeConeSequence

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {I J : CochainComplex C ℤ}

/-- The existing six-term comparison for `F ⋙ G` equals the comparison for `G`
on the actual `F`-image of `φ`, followed by the `G`-image of the comparison for
`F`. The four endpoint components use native short-complex homology composition;
the two cone components use the actual original-target cone-reader composition.
All objects and connecting arrows are the published original six-term objects. -/
theorem exactConeSixTermTransportIso_comp (φ : I ⟶ J) (n : ℤ) :
    exactConeSixTermTransportIso (F ⋙ G) φ n =
      exactConeSixTermTransportIso G ((F.mapHomologicalComplex (.up ℤ)).map φ) n ≪≫
        (G.mapComposableArrows 5).mapIso (exactConeSixTermTransportIso F φ n) := by
  apply Iso.ext
  apply ComposableArrows.hom_ext₅
  · change ((I.sc n).mapHomologyIso (F ⋙ G)).hom =
      ((((F.mapHomologicalComplex (.up ℤ)).obj I).sc n).mapHomologyIso G).hom ≫
        G.map ((I.sc n).mapHomologyIso F).hom
    exact HomologicalComplex.NativeHomologyComposition.comparison_comp_hom (.up ℤ) F G I n
  · change ((J.sc n).mapHomologyIso (F ⋙ G)).hom =
      ((((F.mapHomologicalComplex (.up ℤ)).obj J).sc n).mapHomologyIso G).hom ≫
        G.map ((J.sc n).mapHomologyIso F).hom
    exact HomologicalComplex.NativeHomologyComposition.comparison_comp_hom (.up ℤ) F G J n
  · change exactConeHomologyTransport (F ⋙ G) φ n =
      exactConeHomologyTransport G ((F.mapHomologicalComplex (.up ℤ)).map φ) n ≫
        G.map (exactConeHomologyTransport F φ n)
    exact exactConeHomologyTransport_comp F G φ n
  · change ((I.sc (n + 1)).mapHomologyIso (F ⋙ G)).hom =
      ((((F.mapHomologicalComplex (.up ℤ)).obj I).sc (n + 1)).mapHomologyIso G).hom ≫
        G.map ((I.sc (n + 1)).mapHomologyIso F).hom
    exact HomologicalComplex.NativeHomologyComposition.comparison_comp_hom
      (.up ℤ) F G I (n + 1)
  · change ((J.sc (n + 1)).mapHomologyIso (F ⋙ G)).hom =
      ((((F.mapHomologicalComplex (.up ℤ)).obj J).sc (n + 1)).mapHomologyIso G).hom ≫
        G.map ((J.sc (n + 1)).mapHomologyIso F).hom
    exact HomologicalComplex.NativeHomologyComposition.comparison_comp_hom
      (.up ℤ) F G J (n + 1)
  · change exactConeHomologyTransport (F ⋙ G) φ (n + 1) =
      exactConeHomologyTransport G ((F.mapHomologicalComplex (.up ℤ)).map φ) (n + 1) ≫
        G.map (exactConeHomologyTransport F φ (n + 1))
    exact exactConeHomologyTransport_comp F G φ (n + 1)

/-- The inverse of the actual two-stage six-term comparison first applies the
`G`-image of the first inverse and then the inverse comparison for `G`. These
are inverses of the published isomorphisms, with no extra outcome data. -/
theorem exactConeSixTermTransportIso_comp_inv (φ : I ⟶ J) (n : ℤ) :
    (exactConeSixTermTransportIso (F ⋙ G) φ n).inv =
      (G.mapComposableArrows 5).map (exactConeSixTermTransportIso F φ n).inv ≫
        (exactConeSixTermTransportIso G
          ((F.mapHomologicalComplex (.up ℤ)).map φ) n).inv := by
  change (exactConeSixTermTransportIso (F ⋙ G) φ n).inv =
    (exactConeSixTermTransportIso G ((F.mapHomologicalComplex (.up ℤ)).map φ) n ≪≫
      (G.mapComposableArrows 5).mapIso (exactConeSixTermTransportIso F φ n)).inv
  exact congrArg Iso.inv (exactConeSixTermTransportIso_comp F G φ n)

/-- At any of the six native terms, the forward two-stage comparison is the
second component followed by the `G`-image of the first component. This readout
is uniform in `i : Fin 6` and retains the original endpoint and cone objects. -/
@[reassoc]
theorem exactConeSixTermTransportIso_comp_app (φ : I ⟶ J) (n : ℤ) (i : Fin 6) :
    (exactConeSixTermTransportIso (F ⋙ G) φ n).hom.app i =
      (exactConeSixTermTransportIso G
          ((F.mapHomologicalComplex (.up ℤ)).map φ) n).hom.app i ≫
        G.map ((exactConeSixTermTransportIso F φ n).hom.app i) := by
  exact congrArg (fun e => e.hom.app i) (exactConeSixTermTransportIso_comp F G φ n)

/-- The published native six-term comparison for the identity coefficient is
the identity isomorphism of the actual original six-term sequence. The new
two-stage equality makes the existing comparison an invertible idempotent;
cancellation proves the unit law without constructing another sequence. -/
theorem exactConeSixTermTransportIso_id (φ : I ⟶ J) (n : ℤ) :
    exactConeSixTermTransportIso (𝟭 C) φ n = Iso.refl _ := by
  apply Iso.ext
  have h := congrArg Iso.hom (exactConeSixTermTransportIso_comp (𝟭 C) (𝟭 C) φ n)
  change (exactConeSixTermTransportIso (𝟭 C) φ n).hom =
    (exactConeSixTermTransportIso (𝟭 C) φ n).hom ≫
      (exactConeSixTermTransportIso (𝟭 C) φ n).hom at h
  apply (cancel_epi (exactConeSixTermTransportIso (𝟭 C) φ n).hom).1
  simpa only [comp_id] using h.symm

section ThreeStages

variable {B : Type uB} [Category.{vB} B] [Abelian B]
  (H : E ⥤ B) [H.Additive]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- Three exact coefficients give the same original six-term comparison by
reading the actual twofold image of `φ` under `H`, then applying the `H`-image
of the `G`-comparison and the `G ⋙ H`-image of the `F`-comparison. The four native
endpoint comparisons and two actual cone readers establish this equality. -/
theorem exactConeSixTermTransportIso_three (φ : I ⟶ J) (n : ℤ) :
    exactConeSixTermTransportIso ((F ⋙ G) ⋙ H) φ n =
      (exactConeSixTermTransportIso H
          ((G.mapHomologicalComplex (.up ℤ)).map
            ((F.mapHomologicalComplex (.up ℤ)).map φ)) n ≪≫
        (H.mapComposableArrows 5).mapIso
          (exactConeSixTermTransportIso G
            ((F.mapHomologicalComplex (.up ℤ)).map φ) n)) ≪≫
        ((G ⋙ H).mapComposableArrows 5).mapIso (exactConeSixTermTransportIso F φ n) := by
  apply Iso.ext
  apply ComposableArrows.hom_ext₅
  · change ((I.sc n).mapHomologyIso ((F ⋙ G) ⋙ H)).hom =
      (((((G.mapHomologicalComplex (.up ℤ)).obj
          ((F.mapHomologicalComplex (.up ℤ)).obj I)).sc n).mapHomologyIso H).hom ≫
        H.map ((((F.mapHomologicalComplex (.up ℤ)).obj I).sc n).mapHomologyIso G).hom) ≫
          H.map (G.map ((I.sc n).mapHomologyIso F).hom)
    simpa only [assoc] using
      (ShortComplex.NativeHomologyComposition.mapHomologyIso_three_hom (I.sc n) F G H)
  · change ((J.sc n).mapHomologyIso ((F ⋙ G) ⋙ H)).hom =
      (((((G.mapHomologicalComplex (.up ℤ)).obj
          ((F.mapHomologicalComplex (.up ℤ)).obj J)).sc n).mapHomologyIso H).hom ≫
        H.map ((((F.mapHomologicalComplex (.up ℤ)).obj J).sc n).mapHomologyIso G).hom) ≫
          H.map (G.map ((J.sc n).mapHomologyIso F).hom)
    simpa only [assoc] using
      (ShortComplex.NativeHomologyComposition.mapHomologyIso_three_hom (J.sc n) F G H)
  · change exactConeHomologyTransport ((F ⋙ G) ⋙ H) φ n =
      (exactConeHomologyTransport H
          ((G.mapHomologicalComplex (.up ℤ)).map
            ((F.mapHomologicalComplex (.up ℤ)).map φ)) n ≫
        H.map (exactConeHomologyTransport G
          ((F.mapHomologicalComplex (.up ℤ)).map φ) n)) ≫
          H.map (G.map (exactConeHomologyTransport F φ n))
    simpa only [assoc] using (exactConeHomologyTransport_three F G H φ n)
  · change ((I.sc (n + 1)).mapHomologyIso ((F ⋙ G) ⋙ H)).hom =
      (((((G.mapHomologicalComplex (.up ℤ)).obj
          ((F.mapHomologicalComplex (.up ℤ)).obj I)).sc (n + 1)).mapHomologyIso H).hom ≫
        H.map ((((F.mapHomologicalComplex (.up ℤ)).obj I).sc (n + 1)).mapHomologyIso G).hom) ≫
          H.map (G.map ((I.sc (n + 1)).mapHomologyIso F).hom)
    simpa only [assoc] using
      (ShortComplex.NativeHomologyComposition.mapHomologyIso_three_hom (I.sc (n + 1)) F G H)
  · change ((J.sc (n + 1)).mapHomologyIso ((F ⋙ G) ⋙ H)).hom =
      (((((G.mapHomologicalComplex (.up ℤ)).obj
          ((F.mapHomologicalComplex (.up ℤ)).obj J)).sc (n + 1)).mapHomologyIso H).hom ≫
        H.map ((((F.mapHomologicalComplex (.up ℤ)).obj J).sc (n + 1)).mapHomologyIso G).hom) ≫
          H.map (G.map ((J.sc (n + 1)).mapHomologyIso F).hom)
    simpa only [assoc] using
      (ShortComplex.NativeHomologyComposition.mapHomologyIso_three_hom (J.sc (n + 1)) F G H)
  · change exactConeHomologyTransport ((F ⋙ G) ⋙ H) φ (n + 1) =
      (exactConeHomologyTransport H
          ((G.mapHomologicalComplex (.up ℤ)).map
            ((F.mapHomologicalComplex (.up ℤ)).map φ)) (n + 1) ≫
        H.map (exactConeHomologyTransport G
          ((F.mapHomologicalComplex (.up ℤ)).map φ) (n + 1))) ≫
          H.map (G.map (exactConeHomologyTransport F φ (n + 1)))
    simpa only [assoc] using (exactConeHomologyTransport_three F G H φ (n + 1))

end ThreeStages

end CochainComplex.NativeConeSequence
