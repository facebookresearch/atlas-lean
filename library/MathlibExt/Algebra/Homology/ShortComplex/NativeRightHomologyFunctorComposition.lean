/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.NativeLocalHomologyPreservationComposition
public import MathlibExt.Algebra.Homology.ShortComplex.RightHomologyCharacteristicMap

/-!
# Composition of the native primed right-homology comparisons

The actual public left-homology composition owner does not supply the primed
comparison under right-only preservation. Here two successive right-preserved
data give the original composite right comparison. The existing actual public
`RightHomologyMapData.ofCharacteristics` identifies the two native mapped data
by their original quotient projection and homology inclusion.

All comparison Isos are native `mapHomologyIso'`. The transported original
right-data homology Iso is retained explicitly in the proof, including its
inverse orientation. No expected model or second comparison factory is defined.
The data-preservation prerequisite is the separately FIRST-pending right extension.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uC vC uD vD uE vE uB vB

namespace CategoryTheory.ShortComplex.NativeRightHomologyComposition

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open NativeLocalHomologyPreservationComposition

attribute [local instance] preservesRightHomologyOf_comp

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E]

section TwoStages

variable (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  [S.HasHomology] [(S.map F).HasHomology] [((S.map F).map G).HasHomology]
  [F.PreservesRightHomologyOf S] [G.PreservesRightHomologyOf (S.map F)]

/-- Under actual two-stage right-homology preservation, the native primed
comparison for `F ⋙ G` is the second primed comparison followed by the
`G`-image of the first. The actual public characteristic map identifies the
twice-mapped right data; its original homology Iso and inverse are retained.
No left-homology or finite-exactness assumption is required. -/
theorem mapHomologyIso'_comp :
    S.mapHomologyIso' (F ⋙ G) =
      (S.map F).mapHomologyIso' G ≪≫ G.mapIso (S.mapHomologyIso' F) := by
  let h := S.homologyData.right
  let d := (h.map F).map G
  let γ : RightHomologyMapData (𝟙 (S.map (F ⋙ G))) (h.map (F ⋙ G)) d :=
    RightHomologyMapData.ofCharacteristics (𝟙 _) (𝟙 _)
      (by
        change G.map (F.map h.p) ≫ 𝟙 _ = 𝟙 _ ≫ G.map (F.map h.p)
        simp only [comp_id, id_comp])
      (by
        change 𝟙 _ ≫ G.map (F.map h.ι) = G.map (F.map h.ι) ≫ 𝟙 _
        simp only [id_comp, comp_id])
  have hd : (h.map (F ⋙ G)).homologyIso = d.homologyIso := by
    apply Iso.ext
    have hg := γ.homologyMap_comm
    change homologyMap (𝟙 (S.map (F ⋙ G))) ≫ d.homologyIso.hom =
      (h.map (F ⋙ G)).homologyIso.hom ≫ 𝟙 _ at hg
    simpa only [homologyMap_id, id_comp, comp_id] using hg.symm
  rw [RightHomologyData.mapHomologyIso'_eq h (F ⋙ G),
    RightHomologyData.mapHomologyIso'_eq (h.map F) G,
    RightHomologyData.mapHomologyIso'_eq h F]
  change (h.map (F ⋙ G)).homologyIso ≪≫ (F ⋙ G).mapIso h.homologyIso.symm =
    (d.homologyIso ≪≫ G.mapIso (h.map F).homologyIso.symm) ≪≫
      G.mapIso ((h.map F).homologyIso ≪≫ F.mapIso h.homologyIso.symm)
  rw [hd]
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [G.map_comp]
  simp only [assoc, ← G.map_comp_assoc, Iso.inv_hom_id, G.map_id, id_comp]

/-- The forward primed comparison under right-only local preservation uses
the original second-stage hom followed by `G.map` of the first-stage hom.
Composite right preservation is earned from the actual native mapped data. -/
@[reassoc]
theorem mapHomologyIso'_comp_hom :
    (S.mapHomologyIso' (F ⋙ G)).hom =
      ((S.map F).mapHomologyIso' G).hom ≫ G.map (S.mapHomologyIso' F).hom :=
  congrArg Iso.hom (mapHomologyIso'_comp S F G)

/-- The inverse primed comparison first uses the `G`-image of the first inverse
and then the second inverse. It is the inverse of the actual native primed
comparison, without a supplied inverse reader or left-homology premise. -/
@[reassoc]
theorem mapHomologyIso'_comp_inv :
    (S.mapHomologyIso' (F ⋙ G)).inv =
      G.map (S.mapHomologyIso' F).inv ≫ ((S.map F).mapHomologyIso' G).inv :=
  congrArg Iso.inv (mapHomologyIso'_comp S F G)

end TwoStages

/-- The native primed right-homology comparison of the identity coefficient is
the identity Iso of the original homology object. Its two-stage law makes it
an invertible idempotent; cancellation proves the original unit law. -/
theorem mapHomologyIso'_id (S : ShortComplex C) [S.HasHomology] :
    S.mapHomologyIso' (𝟭 C) = Iso.refl S.homology := by
  apply Iso.ext
  have h := mapHomologyIso'_comp_hom S (𝟭 C) (𝟭 C)
  change (S.mapHomologyIso' (𝟭 C)).hom =
    (S.mapHomologyIso' (𝟭 C)).hom ≫ (S.mapHomologyIso' (𝟭 C)).hom at h
  apply (cancel_epi (S.mapHomologyIso' (𝟭 C)).hom).1
  simpa only [comp_id] using h.symm

section ThreeStages

variable {B : Type uB} [Category.{vB} B] [HasZeroMorphisms B]
  (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B)
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
  [S.HasHomology] [(S.map F).HasHomology] [((S.map F).map G).HasHomology]
  [(((S.map F).map G).map H).HasHomology]
  [F.PreservesRightHomologyOf S] [G.PreservesRightHomologyOf (S.map F)]
  [H.PreservesRightHomologyOf ((S.map F).map G)]

/-- Three actual right-preserving stages give the original forward primed
comparison for `((F ⋙ G) ⋙ H)`: the last comparison, its image of the second,
and its image of the first under `G`. All native objects and local right
preservation conditions are retained, with independent category worlds. -/
@[reassoc]
theorem mapHomologyIso'_three_hom :
    (S.mapHomologyIso' ((F ⋙ G) ⋙ H)).hom =
      (((S.map F).map G).mapHomologyIso' H).hom ≫
        H.map ((S.map F).mapHomologyIso' G).hom ≫
          H.map (G.map (S.mapHomologyIso' F).hom) := by
  simp only [mapHomologyIso'_comp_hom S (F ⋙ G) H,
    mapHomologyIso'_comp_hom S F G, H.map_comp, assoc]

/-- The inverse of the actual three-stage primed comparison uses the image of
the first inverse, the image of the second inverse and then the third inverse.
No finite-exactness, left-homology or expected inverse-map condition is assumed. -/
@[reassoc]
theorem mapHomologyIso'_three_inv :
    (S.mapHomologyIso' ((F ⋙ G) ⋙ H)).inv =
      H.map (G.map (S.mapHomologyIso' F).inv) ≫
        H.map ((S.map F).mapHomologyIso' G).inv ≫
          (((S.map F).map G).mapHomologyIso' H).inv := by
  simp only [mapHomologyIso'_comp_inv S (F ⋙ G) H,
    mapHomologyIso'_comp_inv S F G, H.map_comp, assoc]

end ThreeStages

end CategoryTheory.ShortComplex.NativeRightHomologyComposition
