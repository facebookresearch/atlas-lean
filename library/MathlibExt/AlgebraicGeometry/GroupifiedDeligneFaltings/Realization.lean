/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.Representatives
public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.FractionLines
public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.LineCancellation
public import MathlibExt.AlgebraicGeometry.LineBundleTensor
public import MathlibExt.AlgebraicGeometry.LineBundlePullback

/-!
# Realizing a formal difference of chart weights by a line bundle

In a Deligne–Faltings chart over a commutative monoid, a line realizing a fraction has a
specified isomorphism clearing its denominator. These realizations supply the positive, unit and
product isomorphisms and, for a cartesian chart family, the étale reindexing isomorphisms.
-/

@[expose] public section

open CategoryTheory Opposite Algebra AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.DeligneFaltingsCategories
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves
open MathlibExt.AlgebraicGeometry.ParabolicSheafCategories
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.AlgebraicLineBundleFamilies
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open MathlibExt.AlgebraicGeometry.NativeTensorComparisons

universe u

namespace FractionDescent
noncomputable section

variable {X : Scheme.{u}} {P : CommMonCat.{u}} (D : DeligneFaltingsChart X P)

/-- Clearing the denominator of the quotient line by evaluation. -/
def evIso {B N : X.Modules} (b : IsLineBundle B) (n : IsLineBundle N) :
    moduleTensor X B (quotientModule B N) ≅ N :=
  have _evaluationIso : IsIso (evaluation B N) := evaluation_isIso b n
  asIso (evaluation B N)

/-- The unique isomorphism inducing the given isomorphism after tensoring by `B`. -/
def cancelRight {B M N : X.Modules} (b : IsLineBundle B)
    (e : moduleTensor X M B ≅ moduleTensor X N B) : M ≅ N :=
  (fullyFaithfulRight b).preimageIso e

private lemma cancelRight_spec {B M N : X.Modules} (b : IsLineBundle B)
    (e : moduleTensor X M B ≅ moduleTensor X N B) :
    tensorMap (cancelRight b e).hom (𝟙 B) = e.hom :=
  (fullyFaithfulRight b).map_preimage e.hom

/-- A line for a fraction with a specified isomorphism clearing its denominator. -/
structure Realization {w : Groupification P} (r : Rep w) where
  /-- Underlying module sheaf. -/
  line : X.Modules
  /-- The module sheaf is locally free of rank one. -/
  invertible : IsLineBundle line
  /-- The tensor with the denominator line is identified with the numerator line. -/
  clear : moduleTensor X line (D.module r.den) ≅ D.module r.num

namespace Realization

variable {D} {w : Groupification P}

/-- Realize a representative by the Hom sheaf from its denominator to its numerator. -/
def standard (r : Rep w) : Realization D r where
  line := quotientModule (D.module r.den) (D.module r.num)
  invertible := isLine_quotient (D.line _) (D.line _)
  clear := tensorSwap X _ _ ≪≫ evIso (D.line _) (D.line _)

/-- Clear the denominator after simultaneously multiplying both entries of a representative. -/
def along {r s : Rep w} (H : Realization D r) (f : r ⟶ s) : Realization D s where
  line := H.line
  invertible := H.invertible
  clear := NativeTensorComparisons.tensorIso (Iso.refl H.line)
      ((eqToIso (congrArg D.module f.den.symm)) ≪≫ (D.multiplication r.den f.factor).symm) ≪≫
    (tensorAssociator X _ _ _).symm ≪≫ NativeTensorComparisons.tensorIso H.clear (Iso.refl _) ≪≫
    D.multiplication r.num f.factor ≪≫ eqToIso (congrArg D.module f.num)

/-- Compare two lines by cancelling the denominator at a common refinement. -/
def compareAt {r s t : Rep w} (H : Realization D r) (K : Realization D s) (i : r ⟶ t) (j : s ⟶ t) :
    H.line ≅ K.line := cancelRight (D.line t.den) ((H.along i).clear ≪≫ (K.along j).clear.symm)

/-- The common-denominator comparison commutes with the two refined clearing maps. -/
lemma compareAt_spec {r s t : Rep w} (H : Realization D r) (K : Realization D s) (i : r ⟶ t)
    (j : s ⟶ t) :
    tensorMap (compareAt H K i j).hom (𝟙 (D.module t.den)) ≫ (K.along j).clear.hom = (H.along
      i).clear.hom := by
  unfold compareAt
  rw [cancelRight_spec]
  exact Category.assoc _ _ _ |>.trans ((K.along j).clear.inv_hom_id ▸ Category.comp_id _)

/-- A map commuting with the two refined clearing maps is the common-denominator comparison. -/
lemma compareAt_unique {r s t : Rep w} (H : Realization D r) (K : Realization D s) (i : r ⟶ t)
    (j : s ⟶ t)
    (f : H.line ⟶ K.line) (hf : tensorMap f (𝟙 (D.module t.den)) ≫ (K.along j).clear.hom =
      (H.along i).clear.hom) :
    f = (compareAt H K i j).hom := by
  apply (fullyFaithfulRight (D.line t.den)).map_injective
  exact (cancel_mono (K.along j).clear.hom).mp (hf.trans (compareAt_spec H K i j).symm)

/-- At a fixed common refinement the comparisons compose by cancellation. -/
lemma compareAt_trans {r s t m : Rep w} (H : Realization D r) (K : Realization D s)
    (L : Realization D t)
    (i : r ⟶ m) (j : s ⟶ m) (k : t ⟶ m) :
    (compareAt H K i j).hom ≫ (compareAt K L j k).hom = (compareAt H L i k).hom := by
  apply compareAt_unique
  change (rightTensor (D.module m.den)).map (_ ≫ _) ≫ _ = _
  rw [Functor.map_comp]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (compareAt_spec K L j k)).trans
    (compareAt_spec H K i j))

/-- The comparison computed at a chosen common refinement of two representatives. -/
def compare {r s : Rep w} (H : Realization D r) (K : Realization D s) : H.line ≅ K.line :=
  compareAt H K (IsFiltered.leftToMax r s) (IsFiltered.rightToMax r s)

end Realization

/-- The line realizing a chosen numerator and denominator for this groupification weight. -/
abbrev chosenLine (w : Groupification P) : X.Modules :=
  (Realization.standard (D := D) (Rep.chosen w)).line

/-- Every chosen fraction line is locally free of rank one. -/
lemma chosenLine_invertible (w : Groupification P) : IsLineBundle (chosenLine D w) :=
  (Realization.standard (D := D) (Rep.chosen w)).invertible

/-- Represent the image of a positive label by that label over the unit. -/
def posRep (a : P) : Rep (GrothendieckGroup.of a) := ⟨a, 1, by simp⟩

/-- The original chart line, with its multiplication isomorphism clearing the unit denominator. -/
abbrev posReal (a : P) : Realization D (posRep a) where
  line := D.module a
  invertible := D.line a
  clear := D.multiplication a 1 ≪≫ eqToIso (congrArg D.module (mul_one a))

/-- Identify the chosen fraction line of a positive weight with the original chart line. -/
def positiveIso (a : P) : chosenLine D (GrothendieckGroup.of a) ≅ D.module a :=
  Realization.compare (Realization.standard (Rep.chosen _)) (posReal D a)

/-- Trivialize the unit fraction by the positive comparison and the original chart unit. -/
def chosenUnit : chosenLine D 1 ≅ structureModule X :=
  eqToIso (congrArg (chosenLine D) (map_one GrothendieckGroup.of).symm) ≪≫ positiveIso D 1 ≪≫ D.unit

/-- The positive comparison at one respects the chosen trivialization. -/
lemma chosenPositive_unit : (positiveIso D 1).hom ≫ D.unit.hom =
    eqToHom (congrArg (chosenLine D) (map_one GrothendieckGroup.of)) ≫ (chosenUnit D).hom := by
  simp [chosenUnit]

/-- Interchange the middle tensor factors to pair each line with its denominator. -/
def middleFour (L M N K : X.Modules) :
    moduleTensor X (moduleTensor X L M) (moduleTensor X N K) ≅
      moduleTensor X (moduleTensor X L N) (moduleTensor X M K) :=
  tensorAssociator X _ _ _ ≪≫ NativeTensorComparisons.tensorIso (Iso.refl L)
      ((tensorAssociator X M N K).symm ≪≫
        NativeTensorComparisons.tensorIso (tensorSwap X M N) (Iso.refl K) ≪≫ tensorAssociator X _
          _ _) ≪≫
    (tensorAssociator X _ _ _).symm

/-- Represent the product of two groupification weights by multiplying their fractions. -/
def prodRep {v w : Groupification P} (r : Rep v) (s : Rep w) : Rep (v * w) where
  num := r.num * s.num
  den := r.den * s.den
  spec := by rw [map_mul, map_mul, ← r.spec, ← s.spec]; ac_rfl

/-- Pair the clearing isomorphisms to realize the product by the tensor of the lines. -/
abbrev Realization.prod {v w : Groupification P} {r : Rep v} {s : Rep w}
    (H : Realization D r) (K : Realization D s) : Realization D (prodRep r s) where
  line := moduleTensor X H.line K.line
  invertible := H.invertible.moduleTensor K.invertible
  clear := NativeTensorComparisons.tensorIso (Iso.refl _) (D.multiplication r.den s.den).symm ≪≫
    middleFour H.line K.line (D.module r.den) (D.module s.den) ≪≫
    NativeTensorComparisons.tensorIso H.clear K.clear ≪≫ D.multiplication r.num s.num

/-- Identify the tensor of two chosen lines with the chosen line for the product weight. -/
def chosenMul (v w : Groupification P) :
    moduleTensor X (chosenLine D v) (chosenLine D w) ≅ chosenLine D (v * w) :=
  Realization.compare (Realization.prod D (Realization.standard (Rep.chosen v))
    (Realization.standard (Rep.chosen w))) (Realization.standard (Rep.chosen _))

/-- Apply a monoid homomorphism to the two entries of a fraction. -/
def mapRep {Q : CommMonCat.{u}} (f : P →* Q) {w : Groupification P} (r : Rep w) :
    Rep (groupMap f w) where
  num := f r.num
  den := f r.den
  spec := by simpa only [map_mul, groupMap_of] using congrArg (groupMap f) r.spec

variable {A : DeligneFaltingsSheaves.MonoidSheaf X} (E : Structure A)

/-- Realize the restricted fraction by the étale pullback of the original line. -/
abbrev Realization.pullback {U V : X.Etale} (f : V ⟶ U)
    {w : Groupification (A.obj.obj (op U))} {r : Rep w} (H : Realization (E.chart U) r) :
    Realization (E.chart V) (mapRep (A.obj.map f.op).hom r) where
  line := (Scheme.Modules.pullback f.left).obj H.line
  invertible := H.invertible.pullback f.left
  clear := NativeTensorComparisons.tensorIso (Iso.refl _) (E.reindex f r.den).symm ≪≫
    ((E.tensorPullback f).comparison H.line ((E.chart U).module r.den)).symm ≪≫
    (Scheme.Modules.pullback f.left).mapIso H.clear ≪≫ E.reindex f r.num

/-- Compare the pullback of a chosen line with the chosen line over the restricted weight. -/
def chosenReindex {U V : X.Etale} (f : V ⟶ U) (w : Groupification (A.obj.obj (op U))) :
    (Scheme.Modules.pullback f.left).obj (chosenLine (E.chart U) w) ≅
      chosenLine (E.chart V) (groupMap (A.obj.map f.op).hom w) :=
  Realization.compare (Realization.pullback E f (Realization.standard (Rep.chosen w)))
    (Realization.standard (Rep.chosen _))

end
end FractionDescent

end
