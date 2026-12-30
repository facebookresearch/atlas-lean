/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RootStackArtin.FramePullback
public import MathlibExt.AlgebraicGeometry.RootStackArtin.FramedCoordinates
public import MathlibExt.AlgebraicGeometry.RootStackArtin.RootArrows

/-!
# Coordinates under root reindexing

The section coordinate and the ratio of two power frames restrict by the map on global
sections. The specified module and tensor-power comparisons determine both formulas.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace RootCoordinatePullback
open CategoryTheory _root_.AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open MathlibExt.AlgebraicGeometry.RootStacks FramedCoordinates RootScalars
universe u

variable {X : Scheme.{u}} {L : X.Modules} {s : Section L} {n : ℕ} {W T : Over X}
variable {p : W ⟶ T} (Q : RootReindexing L s n p) (M N : RootsOver L s n T)
variable (e : structureModule T.left ≅ M.module) (f : structureModule T.left ≅ N.module)

/-- Pull back a frame and transport it to the prescribed reindexing of the root. -/
def frame : structureModule W.left ≅ (Q.functor.obj M).module :=
  basis p.left ≪≫ (Scheme.Modules.pullback p.left).mapIso e ≪≫ (Q.underlying.app M).symm

/-- The root section coordinate pulls back under reindexing. -/
lemma pull_section : sectionCoord (Q.functor.obj M) (frame Q M e) = p.left.appTop
    (sectionCoord M e) := by
  let P := Scheme.Modules.pullback p.left
  let c : (Q.functor.obj M).module ≅ P.obj M.module := Q.underlying.app M
  let i := basis p.left
  let m := (Q.functor.obj M).rootSection
  have hm : m ≫ c.hom = i.hom ≫ P.map M.rootSection := Q.section_normalization M
  have h : m ≫ (frame Q M e).inv = i.hom ≫ P.map (M.rootSection ≫ e.inv) ≫ i.inv := by
    change m ≫ (c.hom ≫ P.map e.inv) ≫ i.inv = _
    rw [Category.assoc, ← Category.assoc m, hm, Category.assoc, P.map_comp, Category.assoc]
  exact (congrArg (fun k ↦ scalar W.left (End.of k)) h).trans (scalar_pull p.left _)

/-- The power frame of the reindexed root is the pullback of its original power frame. -/
lemma pull_powerBasis : powerBasis (Q.functor.obj M) (frame Q M e) =
    basis p.left ≪≫ (Scheme.Modules.pullback p.left).mapIso (powerBasis M e) ≪≫
      BaseFrames.pbOver p L := by
  apply Iso.ext
  rw [powerBasis_hom]
  have h := RootArrows.pulledBasis_power Q M e.hom
  have heq : (frame Q M e).hom = RootArrows.pulledBasis Q M e.hom :=
    (Category.assoc ..).symm
  rw [heq, h]
  change (_ ≫ _) ≫ _ = _ ≫ (Scheme.Modules.pullback p.left).map (powerBasis M e).hom ≫ _
  rw [powerBasis_hom]
  exact Category.assoc (basis p.left).hom _ (BaseFrames.pbOver p L).hom

/-- The ratio of two power frames restricts on global units. -/
lemma pull_ratio : ratio (powerBasis (Q.functor.obj M) (frame Q M e)) (powerBasis
    (Q.functor.obj N) (frame Q N f)) =
    Units.map p.left.appTop.hom.toMonoidHom (ratio (powerBasis M e) (powerBasis N f)) := by
  let P := Scheme.Modules.pullback p.left
  let i := basis p.left
  let b := BaseFrames.pbOver p L
  let m := powerBasis M e
  let n := powerBasis N f
  apply Units.ext
  rw [pull_powerBasis, pull_powerBasis, ratio_val]
  change scalar W.left (End.of ((i ≪≫ P.mapIso m ≪≫ b).hom ≫ (i ≪≫ P.mapIso n ≪≫ b).inv)) = _
  have h : (i ≪≫ P.mapIso m ≪≫ b).hom ≫ (i ≪≫ P.mapIso n ≪≫ b).inv =
      i.hom ≫ P.map (m.hom ≫ n.inv) ≫ i.inv := by simp [Functor.map_comp, Category.assoc]
  rw [h]
  exact scalar_pull p.left (End.of (m.hom ≫ n.inv))

end RootCoordinatePullback
end AlgebraicGeometry.RootStackArtin
