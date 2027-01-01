/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RootStacks

/-!
# Transport of root arrows

Transport arrows in the given pseudofunctor to arrows between reindexed root objects.
Evaluating a reindexed power identification on a section agrees with pulling back its original
value.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace RootArrows
open CategoryTheory Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.RootStacks MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open _root_.AlgebraicGeometry.GeneralStackGeometry

universe u

variable {X : Scheme.{u}} {L : X.Modules} {s : Section L} {n : ℕ} (R : RootStack L s n)

/-- In the normalized root stack, arrows between two pulled-back objects are precisely the
section- and power-preserving module isomorphisms between their root reindexings. -/
def homEquiv {U T W : Over X} (a : W ⟶ U) (b : W ⟶ T)
    (x : R.toRelativeStack.Fibre U) (y : R.toRelativeStack.Fibre T) :
    ((R.pseudofunctor.map a.op.toLoc).toFunctor.obj x ⟶
      (R.pseudofunctor.map b.op.toLoc).toFunctor.obj y) ≃
    RootObject.Hom ((R.reindexing a).functor.obj ((R.fibre U).functor.obj x))
      ((R.reindexing b).functor.obj ((R.fibre T).functor.obj y)) :=
  (R.fibre W).fullyFaithfulFunctor.homEquiv.trans
    (Iso.homCongr ((R.mapComparison a).app x) ((R.mapComparison b).app y))

/-- Pull a candidate frame section through the normalized underlying-module comparison. -/
def pulledBasis {U V : Over X} {f : V ⟶ U} (Q : RootReindexing L s n f)
    (M : RootsOver L s n U) (b : Section M.module) : Section (Q.functor.obj M).module :=
  pullbackSection f.left b ≫ (Q.underlying.app M).inv

/-- Evaluating the power frame after reindexing is actual module pullback, including
both over-base isomorphisms. No canonical choice of the given `PullbackPowers` is needed. -/
lemma pulledBasis_power {U V : Over X} {f : V ⟶ U} (Q : RootReindexing L s n f)
    (M : RootsOver L s n U) (b : Section M.module) :
    sectionPower (pulledBasis Q M b) n ≫ (Q.functor.obj M).powerIso.hom =
      pullbackSection f.left (sectionPower b n ≫ M.powerIso.hom) ≫
        (Scheme.Modules.pullbackComp f.left U.hom).hom.app L ≫
        (Scheme.Modules.pullbackCongr f.w).hom.app L := by
  let P := Scheme.Modules.pullback f.left
  let i : (Q.functor.obj M).module ≅ P.obj M.module := Q.underlying.app M
  let j : P.obj (power M.module n) ≅ power (P.obj M.module) n := (Q.powers.comparison n).app _
  have hb : pulledBasis Q M b ≫ i.hom = pullbackSection f.left b := i.eq_comp_inv.mp rfl
  have h := sectionPower_natural (pulledBasis Q M b) i.hom n
  rw [hb] at h
  let m := powerMap i.hom n
  let t := sectionPower (pulledBasis Q M b) n
  have ht : t ≫ m = pullbackSection f.left (sectionPower b n) ≫ j.hom :=
    h.symm.trans (Q.powers.section_normalization _ b n).symm
  let k := P.map M.powerIso.hom
  let d := (Scheme.Modules.pullbackComp f.left U.hom).hom.app L ≫
    (Scheme.Modules.pullbackCongr f.w).hom.app L
  have hp : pullbackSection f.left (sectionPower b n ≫ M.powerIso.hom) =
      pullbackSection f.left (sectionPower b n) ≫ k := by
    unfold pullbackSection
    erw [(Scheme.Modules.pullback f.left).map_comp (sectionPower b n) M.powerIso.hom]
    exact (Category.assoc ..).symm
  rw [hp, Q.power M]
  change t ≫ m ≫ j.inv ≫ k ≫ d = (_ ≫ k) ≫ d
  rw [← Category.assoc t, ht, Category.assoc, j.hom_inv_id_assoc, Category.assoc]

end RootArrows
end AlgebraicGeometry.RootStackArtin
