/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Native identity and three-stage homology coherence

The actual public owner
`MathlibExt.Algebra.Homology.ShortComplex.PreservesHomology` already contains
composition of the native comparison under its two original local preservation
hypotheses. All callers here use that existing owner; no duplicate generic
comparison declarations or comparison proof construction are exported.

The new facts in this module are the native identity comparison and its
forward/inverse three-stage coherence laws. Their proofs use the actual
canonical two-stage comparison without choosing another homology object.
-/

@[expose] public section
set_option autoImplicit false

universe uC vC uD vD uE vE uB vB

namespace CategoryTheory.ShortComplex.NativeHomologyComposition

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E]

/-- The native comparison for the identity functor is the identity isomorphism
of `S.homology`. Its proof uses the native two-stage law: the comparison is an
invertible idempotent, so cancellation makes it the identity. -/
theorem mapHomologyIso_id (S : ShortComplex C) [S.HasHomology] :
    S.mapHomologyIso (𝟭 C) = Iso.refl S.homology := by
  apply Iso.ext
  have h := _root_.CategoryTheory.ShortComplex.mapHomologyIso_comp_hom S (𝟭 C) (𝟭 C)
  change (S.mapHomologyIso (𝟭 C)).hom =
    (S.mapHomologyIso (𝟭 C)).hom ≫ (S.mapHomologyIso (𝟭 C)).hom at h
  apply (cancel_epi (S.mapHomologyIso (𝟭 C)).hom).1
  simpa only [comp_id] using h.symm

section ThreeStages

variable {B : Type uB} [Category.{vB} B] [HasZeroMorphisms B]
  (S : ShortComplex C) [S.HasHomology]
  (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ B)
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- The forward native comparison for three successive exact functors is the
comparison for `H`, followed by the `H`-image of the comparison for `G`, then
the `G ⋙ H`-image of the comparison for `F`. This is an equality of the actual
native maps on the original short complex, with arbitrary independent worlds. -/
@[reassoc]
theorem mapHomologyIso_three_hom :
    (S.mapHomologyIso ((F ⋙ G) ⋙ H)).hom =
      (((S.map F).map G).mapHomologyIso H).hom ≫
        H.map ((S.map F).mapHomologyIso G).hom ≫
          H.map (G.map (S.mapHomologyIso F).hom) := by
  simp only [_root_.CategoryTheory.ShortComplex.mapHomologyIso_comp_hom S (F ⋙ G) H,
    _root_.CategoryTheory.ShortComplex.mapHomologyIso_comp_hom S F G, H.map_comp, assoc]

/-- The inverse native comparison for three successive exact functors applies
the image of the first inverse, the image of the second inverse, and the third
inverse in that order. It is the inverse of the actual three-stage forward law. -/
@[reassoc]
theorem mapHomologyIso_three_inv :
    (S.mapHomologyIso ((F ⋙ G) ⋙ H)).inv =
      H.map (G.map (S.mapHomologyIso F).inv) ≫
        H.map ((S.map F).mapHomologyIso G).inv ≫
          (((S.map F).map G).mapHomologyIso H).inv := by
  simp only [_root_.CategoryTheory.ShortComplex.mapHomologyIso_comp_inv S (F ⋙ G) H,
    _root_.CategoryTheory.ShortComplex.mapHomologyIso_comp_inv S F G, H.map_comp, assoc]

end ThreeStages

end CategoryTheory.ShortComplex.NativeHomologyComposition
