/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Modules.ZeroSchemeSupport

/-!
# Tests for the zero scheme of a section of a line bundle

Sections of the structure sheaf: the unit section vanishes nowhere, the zero section vanishes
everywhere, and the zero scheme of a function is cut out by this function on every affine open
subset.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X : Scheme.{u}}

private theorem isLineBundle_unit : IsLineBundle (𝟙_ X.Modules) := isLineBundle_structureModule X

-- The unit section of the structure sheaf vanishes nowhere.
example : ((zeroSchemeIdeal (𝟙 (𝟙_ X.Modules))).support : Set X) = ∅ := by
  have h : isoLocus (𝟙 (𝟙_ X.Modules)) = ⊤ :=
    top_le_iff.1 (le_isoLocus_iff.2 fun _ _ ↦ Function.bijective_id)
  rw [support_zeroSchemeIdeal isLineBundle_unit, h, Opens.coe_top, Set.compl_univ]

-- The zero section vanishes everywhere.
example : ((zeroSchemeIdeal (0 : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules)).support : Set X) = Set.univ := by
  rw [support_zeroSchemeIdeal isLineBundle_unit, Set.compl_univ_iff]
  refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
  have h := (isIsoOn_isoLocus (0 : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules) _ le_rfl).1
    (show (0 : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules).app _ (toUnitSection _ 1) = Hom.app 0 _ 0 from rfl)
  have : Nonempty (isoLocus (0 : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules)) := ⟨⟨x, hx⟩⟩
  exact one_ne_zero (α := Γ(X, isoLocus (0 : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules))) h

-- The zero scheme of a section `s` of the structure sheaf is cut out by the function `s`.
example (s : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules) (U : X.affineOpens) :
    (zeroSchemeIdeal s).ideal U =
      Ideal.span {ofUnitSection U.1 (s.app U.1 (toUnitSection U.1 1))} := by
  refine Internal.ideal_zeroSchemeIdeal_eq_span_singleton isLineBundle_unit s U
    (e := toUnitSection U.1 1) (fun V hV _ ↦ ?_) ?_
  · have h : (𝟙_ X.Modules).presheaf.map (homOfLE hV).op (toUnitSection U.1 1) =
        toUnitSection V 1 := map_one (X.presheaf.map (homOfLE hV).op).hom
    refine (congrArg Function.Bijective (funext fun g ↦ ?_)).mpr Function.bijective_id
    exact (congrArg (g • ·) h).trans (mul_one g)
  · exact (mul_one (ofUnitSection U.1 (s.app U.1 (toUnitSection U.1 1)))).symm

end AlgebraicGeometry.Scheme.Modules
