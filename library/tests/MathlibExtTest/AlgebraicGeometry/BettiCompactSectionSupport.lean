/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.BettiCompactSectionSupport

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.CompactSupportBetti
open MathlibExt.AlgebraicGeometry.ProperBettiFunctoriality

example (Z : TopCat.{0}) : SectionSupport (𝟙 Z) :=
  SectionSupport.of_isCompact_preimage _ fun {_} h ↦ h

-- The section obtained with this proof has the original adjunction-unit value.
example {Z W : TopCat.{0}} (f : Z ⟶ W) (h : IsProperMap f)
    (F : RationalSheaf W) (s : compactSections F) :
    (sectionPullback f (SectionSupport.of_isCompact_preimage f h.isCompact_preimage) F s).val =
      ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℚ) f).unit.app F).hom.app
        (op ⊤) s.val := rfl
