/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RootStackArtin.RootScalars

/-!
# Pullback of a frame over a fixed base

The pullback of a frame and the comparison with the pullback from the base respect composition
in the slice.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace BaseFrames
open CategoryTheory _root_.AlgebraicGeometry Opposite RootScalars
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
universe u

/-- The native pullback functor for sheaves of modules. -/
abbrev pb {Y Z : Scheme.{u}} (a : Y ⟶ Z) := Scheme.Modules.pullback a

/-- The pulled-back frame, using the canonical frame of the pulled-back unit. -/
def pull {Y Z : Scheme.{u}} {M : Z.Modules} (a : Y ⟶ Z) (b : structureModule Z ≅ M) := basis a ≪≫
    (pb a).mapIso b

/-- Pulling a frame back along a composite agrees with iterated pullback. -/
lemma pull_comp {V Y Z : Scheme.{u}} (a : V ⟶ Y) (f : Y ⟶ Z) {M : Z.Modules}
    (b : structureModule Z ≅ M) :
    pull (a ≫ f) b = pull a (pull f b) ≪≫ (Scheme.Modules.pullbackComp a f).app M := by
  apply Iso.ext
  unfold pull
  rw [basis_comp]
  let c := Scheme.Modules.pullbackComp a f
  have hn := (c.hom.naturality b.hom).symm
  change ((basis a).hom ≫ (pb a).map (basis f).hom ≫ c.hom.app _) ≫ (pb (a ≫ f)).map b.hom =
    ((basis a).hom ≫ (pb a).map ((basis f).hom ≫ (pb f).map b.hom)) ≫ c.hom.app M
  erw [Category.assoc, Category.assoc, hn, (pb a).map_comp, Category.assoc, Category.assoc]
  rfl

/-- Compatibility of section pullback with the module pullback compositor. -/
lemma section_comp {V Y Z : Scheme.{u}} (a : V ⟶ Y) (f : Y ⟶ Z) {M : Z.Modules} (t : Section M) :
    pullbackSection a (pullbackSection f t) ≫ (Scheme.Modules.pullbackComp a f).hom.app M =
      pullbackSection (a ≫ f) t := by
  let c := Scheme.Modules.pullbackComp a f
  change ((basis a).hom ≫ (pb a).map ((basis f).hom ≫ (pb f).map t)) ≫ c.hom.app M =
    (basis (a ≫ f)).hom ≫ (pb (a ≫ f)).map t
  rw [basis_comp]
  have hn := (c.hom.naturality t).symm
  let i := basis a
  let j := basis f
  change (i.hom ≫ (pb a).map (j.hom ≫ (pb f).map t)) ≫ c.hom.app M =
    (i.hom ≫ (pb a).map j.hom ≫ c.hom.app _) ≫ (pb (a ≫ f)).map t
  symm
  erw [Category.assoc, Category.assoc, hn, (pb a).map_comp, Category.assoc, Category.assoc]
  rfl

private lemma section_congr {Y Z : Scheme.{u}} {a b : Y ⟶ Z} (h : a = b) {M : Z.Modules}
    (t : Section M) :
    pullbackSection a t ≫ (Scheme.Modules.pullbackCongr h).hom.app M = pullbackSection b t := by
  subst b
  exact Category.comp_id _

variable {X : Scheme.{u}} {L : X.Modules} {V W B : Over X}

/-- Comparison with the pullback of the fixed module along the structure map. -/
def pbOver (a : W ⟶ B) (L : X.Modules) : (pb a.left).obj ((pb B.hom).obj L) ≅ (pb W.hom).obj L :=
  (Scheme.Modules.pullbackComp a.left B.hom).app L ≪≫ (Scheme.Modules.pullbackCongr a.w).app L

/-- Pull a frame of the prescribed line through a morphism over the base. -/
def over (a : W ⟶ B) (b : structureModule B.left ≅ (pb B.hom).obj L) : structureModule W.left ≅
    (pb W.hom).obj L :=
  pull a.left b ≪≫ pbOver a L

/-- Transport of a prescribed section on the slice agrees with direct pullback. -/
lemma section_over (a : W ⟶ B) (s : Section L) :
    pullbackSection a.left (pullbackSection B.hom s) ≫ (pbOver a L).hom
      = pullbackSection W.hom s := by
  let m := pullbackSection a.left (pullbackSection B.hom s)
  let c := (Scheme.Modules.pullbackComp a.left B.hom).hom.app L
  let d := (Scheme.Modules.pullbackCongr a.w).hom.app L
  exact (Category.assoc m c d).symm.trans (((section_comp a.left B.hom s) =≫ d).trans
    (section_congr a.w s))

end BaseFrames
end AlgebraicGeometry.RootStackArtin
