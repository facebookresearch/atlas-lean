/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GenericSectionMaps
public import MathlibExt.AlgebraicGeometry.MarkedEvaluationTangentChainRule

/-! # Germs of local pullbacks of sections of module sheaves -/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.MarkedHomEvaluationDifferentials (pb_eq)
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections

namespace MathlibExt.AlgebraicGeometry.GenericSectionMaps

/-- For a scheme morphism `f : Y ⟶ X`, a module sheaf `M` on `X`, and a section `s` over
an open `U` of `X`, let `W` be an open in `Y` contained in the preimage of `U`. At every
`y ∈ W`, the germ of the pullback of `s` along the restricted map equals the germ of
the adjunction unit applied to `s` on the full preimage. -/
public lemma germ_localPullbackSection {X Y : Scheme.{0}} (f : Y ⟶ X) (M : X.Modules)
    (U : X.Opens) (W : Y.Opens) (h : W ≤ f ⁻¹ᵁ U) (s : Γ(M,U)) (y : Y) (hy : y ∈ W) :
    ((Scheme.Modules.pullback f).obj M).presheaf.germ W y hy
      (localPullbackSection f M U W h s) =
    ((Scheme.Modules.pullback f).obj M).presheaf.germ (f ⁻¹ᵁ U) y (h hy)
      (localPullback f M U s) := by
  rw [pb_eq]
  exact ((Scheme.Modules.pullback f).obj M).presheaf.germ_res_apply
    (homOfLE h) y hy (localPullback f M U s)

end MathlibExt.AlgebraicGeometry.GenericSectionMaps
