/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RootStackArtin.FramePullback

/-!
# Composition of pullback comparisons

The associativity law for the module pseudofunctor, evaluated on a module, compares three
ordinary pullbacks. Transport along the equalities in a slice gives the same law over a base.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace BaseFrames
open CategoryTheory _root_.AlgebraicGeometry Opposite RootScalars
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
universe u

private lemma over_comp_raw {A B C D : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    (M : D.Modules) :
    (Scheme.Modules.pullbackComp f g).hom.app ((pb h).obj M) ≫ (Scheme.Modules.pullbackComp
      (f ≫ g) h).hom.app M ≫
        (Scheme.Modules.pullbackCongr (Category.assoc f g h)).hom.app M =
      (pb f).map ((Scheme.Modules.pullbackComp g h).hom.app M) ≫ (Scheme.Modules.pullbackComp f
        (g ≫ h)).hom.app M := by
  let i := (Scheme.Modules.pullbackComp f (g ≫ h)).app M
  let j := (pb f).mapIso ((Scheme.Modules.pullbackComp g h).app M)
  let k := (Scheme.Modules.pullbackComp f g).app ((pb h).obj M)
  let l := (Scheme.Modules.pullbackComp (f ≫ g) h).app M
  let a := (Scheme.Modules.pullbackCongr (Category.assoc f g h)).app M
  have H := NatTrans.congr_app (Scheme.Modules.pseudofunctor_associativity f g h) M
  rw [eqToHom_app] at H
  change i.inv ≫ j.inv ≫ 𝟙 _ ≫ k.hom ≫ l.hom = a.inv at H
  rw [Category.id_comp] at H
  change k.hom ≫ l.hom ≫ a.hom = j.hom ≫ i.hom
  have hc : i.inv ≫ j.inv ≫ k.hom ≫ l.hom ≫ a.hom = 𝟙 _ := by
    simpa only [Category.assoc, Iso.inv_hom_id] using H =≫ a.hom
  calc
    _ = j.hom ≫ i.hom ≫ i.inv ≫ j.inv ≫ k.hom ≫ l.hom ≫ a.hom := by simp
    _ = _ := by rw [hc, Category.comp_id]

/-- Associativity of the pullback comparisons transported along a commutative triangle. -/
lemma pbOver_coherence {Y Z T X : Scheme.{u}} (f : Y ⟶ Z) (g : Z ⟶ T) (h : T ⟶ X)
    (z : Z ⟶ X) (y : Y ⟶ X) (hz : g ≫ h = z) (hy : f ≫ z = y) (M : X.Modules) :
    (Scheme.Modules.pullbackComp f g).hom.app ((pb h).obj M) ≫ (Scheme.Modules.pullbackComp
      (f ≫ g) h).hom.app M ≫
      (Scheme.Modules.pullbackCongr (show (f ≫ g) ≫ h = y by rw [Category.assoc, hz,
        hy])).hom.app M =
    (pb f).map ((Scheme.Modules.pullbackComp g h).hom.app M ≫
      (Scheme.Modules.pullbackCongr hz).hom.app M) ≫
      (Scheme.Modules.pullbackComp f z).hom.app M ≫
        (Scheme.Modules.pullbackCongr hy).hom.app M := by
  subst z y
  simpa only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.comp_id] using over_comp_raw f g h M

end BaseFrames
end AlgebraicGeometry.RootStackArtin
