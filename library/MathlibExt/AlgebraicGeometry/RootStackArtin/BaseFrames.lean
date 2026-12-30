/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RootStackArtin.PullbackAssociativity

/-!
# Frames restricted along a composite

Transporting a frame through two objects of the slice is the same as transporting it through
the composite. Both comparisons use the specified module on the base.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace BaseFrames
open CategoryTheory _root_.AlgebraicGeometry Opposite RootScalars
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
universe u

variable {X : Scheme.{u}} {L : X.Modules} {V W B : Over X}

/-- The comparison of the module pulled from the fixed base respects composition in its slice. -/
lemma pbOver_comp (f : V ⟶ W) (g : W ⟶ B) (M : X.Modules) :
    (Scheme.Modules.pullbackComp f.left g.left).app ((pb B.hom).obj M) ≪≫ pbOver (f ≫ g) M =
      (pb f.left).mapIso (pbOver g M) ≪≫ pbOver f M := by
  apply Iso.ext
  simp only [pbOver, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Over.comp_left]
  exact pbOver_coherence f.left g.left B.hom W.hom V.hom g.w f.w M

/-- Pulling a chosen frame on the base first to an intermediate chart and then to a test scheme
is the same as pulling it back along the composite. -/
lemma over_comp (f : V ⟶ W) (g : W ⟶ B) (b : structureModule B.left ≅ (pb B.hom).obj L) :
    over (f ≫ g) b = over f (over g b) := by
  let P := pb f.left
  change pull (f.left ≫ g.left) b ≪≫ pbOver (f ≫ g) L =
    (basis f.left ≪≫ P.mapIso (pull g.left b ≪≫ pbOver g L)) ≪≫ pbOver f L
  rw [pull_comp, Iso.trans_assoc, pbOver_comp]
  simp only [pull, Functor.mapIso_trans, Iso.trans_assoc]
  rfl

end BaseFrames
end AlgebraicGeometry.RootStackArtin
