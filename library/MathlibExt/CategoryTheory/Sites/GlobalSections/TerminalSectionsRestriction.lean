/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions are adapted from AxiomMath/Stacks,
StacksFrontier/CategoryTheory/Sites/GlobalSections/TerminalSectionsRestriction.lean
commit ea58435651f8d008abd1b5ec5e534e75a56957bb.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Upstream project authors: Kenny Lau, Brian Nugent, Ashvin A. Swaminathan, Yunzhou Xie.
-/
module

public import MathlibExt.CategoryTheory.Sites.GlobalSections.RestrictionOfGlobalSections

/-!
# Sections at two terminal objects, for an arbitrary coefficient category

`CategoryTheory.Sheaf.ΓNatIsoSheafSections` identifies global sections with the sections over a
terminal object of the site. For two terminal objects `T` and `T'`, the two identifications
differ by restriction along the unique arrow `T' ⟶ T`. This file proves it for sheaves with
values in an arbitrary category, from the evaluation
`CategoryTheory.Sheaf.ΓNatIsoSheafSections_hom_app_general`.

## Main results

* `CategoryTheory.Sheaf.ΓNatIsoSheafSections_hom_app_map_general` — the statement above.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v u' v'

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {A : Type u'} [Category.{v'} A] [HasWeakSheafify J A] [HasTerminal C]

/-- **The identifications of global sections with the sections at two terminal objects differ by
restriction.** For terminal objects `T` and `T'` of the site and the unique arrow `f : T' ⟶ T`,
composing the identification at `T` with restriction along `f` gives the identification at
`T'`, for sheaves with values in any category. -/
theorem ΓNatIsoSheafSections_hom_app_map_general {T T' : C} (hT : IsTerminal T)
    (hT' : IsTerminal T') (f : T' ⟶ T) (F : Sheaf J A) :
    (ΓNatIsoSheafSections J A hT).hom.app F ≫ F.obj.map f.op =
      (ΓNatIsoSheafSections J A hT').hom.app F := by
  rw [ΓNatIsoSheafSections_hom_app_general, ΓNatIsoSheafSections_hom_app_general]
  exact F.ΓRes_map f.op

end CategoryTheory.Sheaf

end
