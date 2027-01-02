/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicGeometry.Modules.AffineRestrictionScalarSquare
public import MathlibExt.AlgebraicGeometry.Morphisms.ClosedImmersionAffineRestriction

public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct ChangeOfRings
noncomputable section
universe u

section ArbitraryAffineCoefficient

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable (U : Y.Opens) (hU : IsAffineOpen U) (hX : IsAffineOpen (f ⁻¹ᵁ U))
variable (M : ModuleCat.{u} Γ(X, f ⁻¹ᵁ U))

-- The comparison for the principal open of the zero section.
example :
    (ModuleCat.extendScalars (Y.presheaf.map (homOfLE (Y.basicOpen_le (0 : Γ(Y, U)))).op).hom).obj
        ((ModuleCat.restrictScalars (f.app U).hom).obj M) ≅
      (ModuleCat.restrictScalars (f.app (Y.basicOpen (0 : Γ(Y, U)))).hom).obj
        ((ModuleCat.extendScalars (X.presheaf.map (homOfLE
          (show f ⁻¹ᵁ Y.basicOpen (0 : Γ(Y, U)) ≤ f ⁻¹ᵁ U from fun _ hx =>
            Y.basicOpen_le (0 : Γ(Y, U)) hx)).op).hom).obj M) :=
  affineSupportedBasicOpenIso f U hU hX 0 M

example (r : Γ(Y, U)) (s : Γ(Y, Y.basicOpen r)) (m : M) :
    (affineSupportedBasicOpenIso f U hU hX r M).hom
      (s ⊗ₜ[Γ(Y, U), (Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op).hom] m) =
        f.app (Y.basicOpen r) s ⊗ₜ[Γ(X, f ⁻¹ᵁ U),
          (X.presheaf.map (homOfLE
            (show f ⁻¹ᵁ Y.basicOpen r ≤ f ⁻¹ᵁ U from fun _ hx => Y.basicOpen_le r hx)).op).hom] m :=
  affineSupportedBasicOpenIso_hom_tmul f U hU hX r M s m

end ArbitraryAffineCoefficient

section OriginalGermAndComposition

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f]
variable (U V W : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen W)
variable (hVU : V ≤ U) (hWV : W ≤ V)

/-- The section restriction composes through an intermediate affine open. -/
theorem originalRestrictionComposition (a : Γ(X, f ⁻¹ᵁ U)) :
    closedImmersionAffineRestrictionMap f V W hV hW hWV
      (closedImmersionAffineRestrictionMap f U V hU hV hVU a) =
      closedImmersionAffineRestrictionMap f U W hU hW (hWV.trans hVU) a :=
  closedImmersionAffineRestrictionMap_trans f U V hU hV hVU W hW hWV a

example (x : X) (hx : f x ∈ W) (a : Γ(X, f ⁻¹ᵁ U)) :
    X.presheaf.germ (f ⁻¹ᵁ W) x hx
        (closedImmersionAffineRestrictionMap f U W hU hW (hWV.trans hVU) a) =
      X.presheaf.germ (f ⁻¹ᵁ U) x (hVU (hWV hx)) a :=
  closedImmersionAffineRestrictionMap_germ f U W hU hW (hWV.trans hVU) x hx a

end OriginalGermAndComposition
