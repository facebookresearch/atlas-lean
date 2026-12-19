/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# The actual semilinear view of the native scalar-extension unit

Fix an arbitrary homomorphism σ:R→S of commutative rings. The native
extension/restriction adjunction supplies its original R-linear unit
X→Res_σ(Ext_σ X). The underlying target carrier is the native S-module
Ext_σ X, and restriction of scalars uses its original σ action.

The same actual unit therefore has a σ-semilinear view. No new extension,
restriction, adjunction, tensor factory or module instance is introduced.
The source carrier height contains the independent ring S world, as
required by the actual native adjunction; native ULift can supply that
common height for arbitrary original modules.

Common notation: \(u_X\) is the σ-semilinear view of the actual native adjunction unit \(\eta_X\).

Source: ModuleCat.extendRestrictScalarsAdj's original unit and the native
restriction-scalars scalar characteristic.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.NativeScalarExtensionSemilinearUnit

open CategoryTheory

universe uR uS v

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]
variable (σ : R →+* S)

/-- The actual native adjunction unit has a σ-semilinear view
X→Ext_σ X. Its underlying map, source world and native extension carrier
remain unchanged; no comparison isomorphism or scalar instance is an input.

\(u_X:X\to_\sigma\operatorname{Ext}_\sigma X\) is the actual native adjunction unit.

Source: the original native unit and restriction-scalars scalar equation. -/
def nativeScalarExtensionUnitSemilinear (X : ModuleCat.{max v uS} R) :
    X →ₛₗ[σ] (ModuleCat.extendScalars σ).obj X where
  toFun := ((ModuleCat.extendRestrictScalarsAdj σ).unit.app X).hom
  map_add' x y := ((ModuleCat.extendRestrictScalarsAdj σ).unit.app X).hom.map_add x y
  map_smul' r x := by
    have hs := ((ModuleCat.extendRestrictScalarsAdj σ).unit.app X).hom.map_smul r x
    simpa only [ModuleCat.restrictScalars.smul_def] using hs

/-- The semilinear unit retains the original native adjunction unit value.
The target carrier is the same native scalar-extension object.

\(u_X(x)=\eta_X(x)\) on the unchanged native extension carrier.

Source: the literal semilinear view of the original unit map. -/
theorem nativeScalarExtensionUnitSemilinear_value (X : ModuleCat.{max v uS} R) (x : X) :
    nativeScalarExtensionUnitSemilinear σ X x =
      ((ModuleCat.extendRestrictScalarsAdj σ).unit.app X).hom x := rfl

/-- Actual native source morphisms preserve the semilinear unit square.
The equation is the original adjunction unit naturality after reading
the unchanged source and scalar-extension carriers.

\(\operatorname{Ext}_\sigma(f)u_X=u_Yf\).

Source: native unit naturality and the literal semilinear-unit values. -/
theorem nativeScalarExtensionUnitSemilinear_naturality
    {X Y : ModuleCat.{max v uS} R} (f : X ⟶ Y) :
    ((ModuleCat.extendScalars σ).map f).hom.comp (nativeScalarExtensionUnitSemilinear σ X) =
      (nativeScalarExtensionUnitSemilinear σ Y).comp f.hom := by
  apply LinearMap.ext
  intro x
  have hs := (ModuleCat.extendRestrictScalarsAdj σ).unit.naturality f
  have hv := congrArg (fun g : X ⟶
      (ModuleCat.restrictScalars σ).obj ((ModuleCat.extendScalars σ).obj Y) => g.hom x) hs
  exact hv.symm

end MathlibExt.NativeScalarExtensionSemilinearUnit
