/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings

/-!
# Checks for groupification of Deligne–Faltings lines

Clear the denominator of a signed weight, recover the positive unit section, and restrict
an inverse weight along a map of étale schemes. A noncancellative chart fixture checks the
constructed positive comparison against clearing at two explicit common refinements.
-/

noncomputable section

open CategoryTheory Algebra AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries AlgebraicLineBundleFamilies
open DeligneFaltingsSheaves ParabolicSheafCategories

universe u
variable {X : Scheme.{u}} {A : DeligneFaltingsSheaves.MonoidSheaf X} (D : Structure A)

private abbrev G := groupifiedDeligneFaltings X A D

example (U : X.Etale) (a b : A.obj.obj (op U)) :
    moduleTensor U.left (((G D).chart U).line (GrothendieckGroup.of a / GrothendieckGroup.of b))
      ((D.chart U).module b) ≅ (D.chart U).module a :=
  let c := (G D).chart U
  NativeTensorComparisons.tensorIso (Iso.refl _) (c.positive b).symm ≪≫
    c.multiplication _ _ ≪≫ eqToIso (congrArg c.line (div_mul_cancel _ _)) ≪≫ c.positive a

example (U : X.Etale) :
    (D.chart U).sectionMap 1 ≫ (((G D).chart U).positive 1).inv ≫
      eqToHom (congrArg ((G D).chart U).line (map_one GrothendieckGroup.of)) ≫
      ((G D).chart U).unit.hom = 𝟙 _ := by
  rw [← ((G D).chart U).positive_unit, Iso.inv_hom_id_assoc, (D.chart U).unit_section]

example {U V : X.Etale} (f : V ⟶ U) (w : Groupification (A.obj.obj (op U))) :
    (Scheme.Modules.pullback f.left).obj (((G D).chart U).line w⁻¹) ≅
      ((G D).chart V).line (groupMap (A.obj.map f.op).hom w)⁻¹ :=
  (G D).reindex f w⁻¹ ≪≫ eqToIso (congrArg ((G D).chart V).line (map_inv _ w))

namespace StabilizedComparison

open FractionDescent DeligneFaltingsCategories
-- In the multiplicative monoid ℕ × ℕ, (0, 1) ≠ 1, but any (0, n) equalizes them.
-- Varying the second coordinate gives distinct common denominators, unlike the unique
-- common denominator for 0/1 and 1/1 in ℕ alone.
variable {P : CommMonCat.{u}} (φ : ℕ × ℕ →* P)

private abbrev d (n : ℕ) : P := φ (0, n)

private lemma absorbs (n : ℕ) : d φ 1 * d φ n = d φ n := by
  change φ (0, 1) * φ (0, n) = φ (0, n)
  rw [← map_mul]
  exact congrArg φ (Prod.ext (zero_mul _) (one_mul _))

private lemma sameWeight : GrothendieckGroup.of (d φ 1) = GrothendieckGroup.of (1 : P) := by
  apply mul_right_cancel (b := GrothendieckGroup.of (d φ 1))
  calc
    _ = GrothendieckGroup.of (d φ 1 * d φ 1) := (map_mul GrothendieckGroup.of _ _).symm
    _ = GrothendieckGroup.of (d φ 1) := congrArg GrothendieckGroup.of (absorbs φ 1)
    _ = _ := by rw [map_one, one_mul]

private abbrev common (n : ℕ) := (posRep (1 : P)).stabilize (d φ n)

private def fromZero (n : ℕ) : (posRep (d φ 1)).rename (sameWeight φ) ⟶ common φ n :=
  ⟨d φ n, (absorbs φ n).trans (one_mul _).symm, rfl⟩

private abbrev fromOne (n : ℕ) : posRep (1 : P) ⟶ common φ n :=
  Rep.transition _ (d φ n)

example : let φ := MonoidHom.id (ℕ × ℕ)
    let p := posRep (P := CommMonCat.of (ℕ × ℕ)) (φ (0, 1))
    let q := posRep (P := CommMonCat.of (ℕ × ℕ)) 1
    p.num * q.den ≠ q.num * p.den ∧ common (P := CommMonCat.of (ℕ × ℕ)) φ 1 ≠ common φ 2 := by
  constructor
  · decide
  · intro h
    exact (by decide : (1 : ℕ) ≠ 2) (congrArg (fun r ↦ r.den.2) h)

variable (U : X.Etale) (φU : ℕ × ℕ →* A.obj.obj (op U))

private abbrev actual :=
  (((G D).chart U).positive (d φU 1)).inv ≫
    eqToHom (congrArg ((G D).chart U).line (sameWeight φU)) ≫ (((G D).chart U).positive 1).hom

private abbrev atDen (n : ℕ) :=
  Realization.compareAt ((posReal (D.chart U) (d φU 1)).rename (sameWeight φU))
    (posReal (D.chart U) 1) (fromZero φU n) (fromOne φU n)

private lemma rename_source {v v' w : Groupification P} {r : Rep v} {s : Rep w}
    {C : DeligneFaltingsChart X P} {H : Realization C r} {K : Realization C s}
    {f : H.line ⟶ K.line} (h : v = v') (hf : Tracks H K f) : Tracks (H.rename h) K f := by
  cases h; exact hf

private lemma compare_positive_at {C : DeligneFaltingsChart X P} {a b : P}
    (h : GrothendieckGroup.of a = GrothendieckGroup.of b) {t : Rep (GrothendieckGroup.of b)}
    (i : (posRep a).rename h ⟶ t) (j : posRep b ⟶ t) :
    (positiveIso C a).inv ≫ eqToHom (congrArg (chosenLine C) h) ≫ (positiveIso C b).hom =
      (Realization.compareAt ((posReal C a).rename h) (posReal C b) i j).hom := by
  have invPos := Tracks.inv (H := std C (GrothendieckGroup.of a)) (K := posReal C a)
    (e := positiveIso C a) (trackPos C a)
  have norm := invPos.trans ((trackCast C h).trans (trackPos C b))
  have hn := rename_source h norm
  exact Realization.compareAt_unique _ _ i j _ (hn.clear i j)

example (hinj : Function.Injective φU) : common φU 1 ≠ common φU 2 ∧
    actual D U φU = (atDen D U φU 1).hom ∧ actual D U φU = (atDen D U φU 2).hom := by
  have at_n (n : ℕ) := compare_positive_at (C := D.chart U) (sameWeight φU)
    (fromZero φU n) (fromOne φU n)
  refine ⟨?_, at_n 1, at_n 2⟩
  intro equal
  have den := congrArg Rep.den equal
  change 1 * d φU 1 = 1 * d φU 2 at den
  simp only [one_mul] at den
  exact (by decide : (1 : ℕ) ≠ 2) (congrArg Prod.snd (hinj den))

end StabilizedComparison

end
