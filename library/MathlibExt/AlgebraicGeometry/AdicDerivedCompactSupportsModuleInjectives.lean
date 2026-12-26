/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.AdicDerivedCompactSupports
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Sites.Equivalence

/-!
# Enough injectives for continuous coefficient modules

For a scheme $X$ with underlying space in `Type` and a topological commutative ring $E$ in
`Type`, the category of sheaves of modules over the continuous coefficient ring $E_X$ on the
small pro-étale site of $X$ has enough injectives. The proof uses the Grothendieck abelian
category of sheaves of modules on a model of the site in the same universe as the modules.

## References

* The Stacks Project, Theorem 19.8.4 (Tag 01DU), https://stacks.math.columbia.edu/tag/01DU.
* The Stacks Project, Theorem 19.11.7 (Tag 079H), https://stacks.math.columbia.edu/tag/079H,
  for the Grothendieck abelian category argument.
-/

namespace MathlibExt.AlgebraicGeometry.AdicDerivedCompactSupportsModuleInjectives

open _root_.CategoryTheory Opposite _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open MathlibExt.AlgebraicGeometry.AdicDerivedCompactSupports
open MathlibExt.AlgebraicGeometry.ContinuousAdicRingModules

/-- For a topological commutative ring `E : Type` and every scheme `X` in universe zero, the
category of sheaves of modules over the continuous coefficient ring `E_X` on the small pro-étale
site of `X` has enough injectives. -/
public theorem moduleInjectives (E : Type) [CommRing E] [TopologicalSpace E]
    [IsTopologicalRing E] : ModuleInjectives E := by
  refine ⟨fun X ↦ ?_⟩
  let e : X.ProEt ≌ AsSmall.{1} X.ProEt := AsSmall.equiv
  let J := ProEt.topology X
  let K := e.inverse.inducedTopology J
  let R : Sheaf J RingCat.{1} := coefficientRing E X
  let S := (e.inverse.sheafPushforwardContinuous RingCat.{1} K J).obj R
  let φ : R ⟶ (e.functor.sheafPushforwardContinuous RingCat.{1} J K).obj S :=
    ⟨Functor.whiskerRight (NatTrans.op e.unitInv) R.obj⟩
  let ψ : S ⟶ (e.inverse.sheafPushforwardContinuous RingCat.{1} K J).obj R := 𝟙 S
  -- The identity on the restricted ring and the inverse site unit give inverse pushforwards.
  let eqv : SheafOfModules.{1} S ≌ SheafOfModules.{1} R := by
    refine SheafOfModules.pushforwardPushforwardEquivalence e φ ψ ?_ ?_
    · ext1
      apply NatTrans.ext
      funext U
      change R.obj.map (e.inverse.map (e.counit.app U.unop)).op =
        𝟙 _ ≫ R.obj.map (e.unitInv.app (e.inverse.obj U.unop)).op
      rw [Category.id_comp, e.unitInv_app_inverse]
    · ext1
      apply NatTrans.ext
      funext U
      change R.obj.map (e.unitInv.app U.unop).op ≫ 𝟙 _ ≫ R.obj.map (e.unit.app U.unop).op = 𝟙 _
      rw [Category.id_comp, ← Functor.map_comp, ← op_comp, e.unitIso_hom_inv_id_app U.unop]
      exact R.obj.map_id U
  let : EnoughInjectives (SheafOfModules.{1} S) := IsGrothendieckAbelian.enoughInjectives
  exact EnoughInjectives.of_equivalence eqv.inverse

end MathlibExt.AlgebraicGeometry.AdicDerivedCompactSupportsModuleInjectives
