/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.AdicModuleSectionsPushforward

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry AdicRingedSiteOperations AdicDerivedCompactSupports
open MathlibExt.AlgebraicGeometry.AdicModuleSectionsPushforward

-- The public comparison itself computes to restriction along the inverse terminal isomorphism.
example (E : Type) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
    {X Y : Scheme} (p : X ⟶ Y) [ModuleInjectives E] (M : ModuleSheaf E X)
    (s : (sections E Y).obj ((pushforward E p).obj M)) :
    ((sectionsPushforwardNormalization E p).ordinary.hom.app M) s =
      M.val.map (baseChangeTerminalIso p).inv.op s := rfl

-- Sections on X have unique preimages on the terminal object after direct image.
example (E : Type) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
    {X Y : Scheme} (p : X ⟶ Y) [ModuleInjectives E] (M : ModuleSheaf E X)
    (y : (sections E X).obj M) :
    ∃! x : (sections E Y).obj ((pushforward E p).obj M),
      M.val.map (baseChangeTerminalIso p).inv.op x = y := by
  let h := sectionsPushforwardNormalization E p
  let e := h.ordinary.app M
  refine ⟨e.inv y, ?_, ?_⟩
  · exact (h.sections_normalization M (e.inv y)).symm.trans (Iso.inv_hom_id_apply e y)
  · intro x hx
    apply (ConcreteCategory.bijective_of_isIso e.hom).injective
    exact (h.sections_normalization M x).trans (hx.trans (Iso.inv_hom_id_apply e y).symm)
