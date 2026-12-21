/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.AdicRingedRefinementPasting

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry AdicRingedSiteOperations AdicDerivedCompactSupports
open MathlibExt.AlgebraicGeometry.AdicRingedRefinementPasting
open WantedExt.AlgebraicGeometry.AdicDerivedCompactSupportsWanted

-- On sections, the comparison is restriction along the inverse of the pasting of base changes.
example (E : Type) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
    {X S : Scheme} {f : X ⟶ S} {c d : Compactification f} (r : Refinement c d)
    (M : ModuleSheaf E X) (U : c.ambient.ProEt)
    (s : ((pushforward E r.map).obj ((pushforward E d.openMap).obj M)).val.obj (op U)) :
    (((ringedRefinementPasting E r).pushforwardIso.hom.app M).val.app (op U)) s =
      M.val.map (((refinementSitePasting r).inv.app U).op) s := rfl

-- The comparison is an isomorphism, so restriction along the pasting has an inverse on
-- sections of the composite direct image.
example (E : Type) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
    {X S : Scheme} {f : X ⟶ S} {c d : Compactification f} (r : Refinement c d)
    (M : ModuleSheaf E X) (U : c.ambient.ProEt)
    (y : ((pushforward E c.openMap).obj M).val.obj (op U)) :
    ∃ x : ((pushforward E r.map).obj ((pushforward E d.openMap).obj M)).val.obj (op U),
      M.val.map (((refinementSitePasting r).inv.app U).op) x = y := by
  let h := ringedRefinementPasting E r
  let e := h.pushforwardIso.app M
  refine ⟨(e.inv.val.app (op U)) y, ?_⟩
  refine (h.sections_normalization M U _).symm.trans ?_
  change ((e.inv ≫ e.hom).val.app (op U)) y = y
  rw [e.inv_hom_id]
  rfl
