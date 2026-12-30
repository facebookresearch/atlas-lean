/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicPowerQuotientModels
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Morphisms into the specified finite product

The product charts identify morphisms into the iterated product with tuples of morphisms
from the same test scheme. The power of an affine smooth scheme remains affine.
-/

@[expose] public noncomputable section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels FiniteTransferProductModels
open MotivicFinitePowerCycles MotivicPowerQuotientModels MotivicFinitePermutationModels
namespace MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient
variable {k : Type} [Field k] (P : SmoothProductSystem k)

/-- The chosen product as the cartesian tensor product in schemes over the field. -/
def pairIso (X Y : SmoothScheme k) : (P.obj X Y).scheme ≅ X.scheme ⊗ Y.scheme :=
  Over.isoMk (P.geometry X Y).iso (P.geometry X Y).base_eq

/-- The pair of two scheme-valued points in the chosen smooth product presentation. -/
def pair {T : Over (Spec (.of k))} {X Y : SmoothScheme k}
    (f : T ⟶ X.scheme) (g : T ⟶ Y.scheme) : T ⟶ (P.obj X Y).scheme :=
  lift f g ≫ (pairIso P X Y).inv

/-- The first coordinate of a pair is its first entry. -/
@[simp]
theorem pairFirst {T : Over (Spec (.of k))} {X Y : SmoothScheme k}
    (f : T ⟶ X.scheme) (g : T ⟶ Y.scheme) : pair P f g ≫ (P.geometry X Y).fst = f := by
  change (lift f g ≫ (pairIso P X Y).inv) ≫ ((pairIso P X Y).hom ≫ fst _ _) = _
  simp

/-- The second coordinate of a pair is its second entry. -/
@[simp]
theorem pairSecond {T : Over (Spec (.of k))} {X Y : SmoothScheme k}
    (f : T ⟶ X.scheme) (g : T ⟶ Y.scheme) : pair P f g ≫ (P.geometry X Y).snd = g := by
  change (lift f g ≫ (pairIso P X Y).inv) ≫ ((pairIso P X Y).hom ≫ snd _ _) = _
  simp

/-- Equality of the two coordinates detects equality of points of the chosen product. -/
theorem pairExt {T : Over (Spec (.of k))} {X Y : SmoothScheme k}
    {f g : T ⟶ (P.obj X Y).scheme} (hf : f ≫ (P.geometry X Y).fst = g ≫ (P.geometry X Y).fst)
    (hg : f ≫ (P.geometry X Y).snd = g ≫ (P.geometry X Y).snd) : f = g := by
  apply (cancel_mono (pairIso P X Y).hom).mp
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc]
    exact hf
  · rw [Category.assoc, Category.assoc]
    exact hg

/-- The unique map from a test scheme into the specified field-spectrum presentation. -/
def pointUnit (T : Over (Spec (.of k))) : T ⟶ P.unit.scheme :=
  Over.homMk (T.hom ≫ P.unitIso.inv) (by rw [P.unit_base]; simp)

/-- The point of the chosen power with the given finite tuple of coordinates. -/
def tuple {T : Over (Spec (.of k))} (X : SmoothScheme k) :
    ∀ n, (Fin n → (T ⟶ X.scheme)) → (T ⟶ (powerObj P X n).scheme)
  | 0, _ => pointUnit P T
  | n + 1, f => pair P (f 0) (tuple X n (fun j => f j.succ))

/-- Projecting a tuple onto coordinate `j` recovers its `j`th entry. -/
@[reassoc (attr := simp)]
theorem tupleProj {T : Over (Spec (.of k))} (X : SmoothScheme k) (n : ℕ)
    (f : Fin n → (T ⟶ X.scheme)) (j : Fin n) : tuple P X n f ≫ powerProjection P X n j = f j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · exact pairFirst P ..
    · change pair P _ _ ≫ ((P.geometry X (powerObj P X n)).snd ≫ powerProjection P X n i) = _
      let gs := tuple P X n (fun j => f j.succ)
      let snd' : (P.obj X (powerObj P X n)).scheme ⟶ (powerObj P X n).scheme :=
        (P.geometry X (powerObj P X n)).snd
      let pr : (powerObj P X n).scheme ⟶ X.scheme := powerProjection P X n i
      exact (Category.assoc (pair P (f 0) gs) snd' pr).symm.trans
        ((congrArg (· ≫ pr) (pairSecond P (f 0) gs)).trans (ih _ _))

/-- Two points of the chosen finite power agree when their coordinates agree. -/
theorem tupleExt {T : Over (Spec (.of k))} (X : SmoothScheme k) (n : ℕ)
    {f g : T ⟶ (powerObj P X n).scheme}
    (h : ∀ i, f ≫ powerProjection P X n i = g ≫ powerProjection P X n i) : f = g := by
  induction n with
  | zero =>
    apply Over.OverMorphism.ext
    apply (cancel_mono P.unitIso.hom).mp
    rw [← P.unit_base]
    exact (Over.w f).trans (Over.w g).symm
  | succ n ih =>
    apply pairExt P (h 0)
    apply ih
    intro j
    change (f ≫ _) ≫ _ = (g ≫ _) ≫ _
    erw [Category.assoc, Category.assoc]
    exact h j.succ

/-- Every finite power of an affine smooth scheme in the chosen product system is affine. -/
theorem powerAffine (X : SmoothScheme k) [IsAffine X.scheme.left] (n : ℕ) :
    IsAffine (powerObj P X n).scheme.left := by
  induction n with
  | zero =>
    change IsAffine P.unit.scheme.left
    exact IsAffine.of_isIso P.unitIso.hom
  | succ n ih =>
    change IsAffine (P.obj X (powerObj P X n)).scheme.left
    have h : IsAffine (productScheme X (powerObj P X n)) :=
      inferInstanceAs (IsAffine (pullback X.scheme.hom (powerObj P X n).scheme.hom))
    let e : (P.obj X (powerObj P X n)).scheme.left ≅ productScheme X (powerObj P X n) :=
      (P.geometry X (powerObj P X n)).iso
    exact IsAffine.of_isIso e.hom

end MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient
