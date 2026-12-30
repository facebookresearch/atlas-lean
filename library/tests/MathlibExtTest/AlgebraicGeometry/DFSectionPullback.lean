/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFSectionPullback

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections

universe u

-- Multiply before the first pullback or after the second, on a smaller open.
example {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) {L : X.Modules}
    {U : X.Opens} {V : Y.Opens} {W : Z.Opens}
    (h : V ≤ f ⁻¹ᵁ U) (k : W ≤ g ⁻¹ᵁ V) (r : Γ(X, U)) (s : Γ(L, U)) :
    ((pullbackComp g f).hom.app L).app W
      (localPullbackOn g _ V W k (localPullbackOn f L U V h (r • s))) =
    (g ≫ f).appLE U W (fun _ hx => h (k hx)) r •
      localPullbackOn (g ≫ f) L U W (fun _ hx => h (k hx)) s := by
  exact (comp_hom_localPullbackOn f h g k (r • s)).trans
    (localPullbackOn_smul (g ≫ f) (fun _ hx => h (k hx)) r s)
