/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.CompatiblePair
public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ReplacementHomProjection

/-! # Hom complexes of the category of a chosen family of replacements -/

@[expose] public noncomputable section

open CategoryTheory MathlibExt.DGSource CochainComplex
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels

namespace MathlibExt.CategoryTheory.DGReplacementIndex

universe u
variable {k : Type u} [CommRing k] {Q C : DGCat k}
    (F : EnrichedFunctor (Cochains k) Q (RightModule k C))
    (R : ∀ x : Q, ModuleReplacement (F.obj x))

/-- An index with a chosen replacement family as parameter, not as an additional object field. -/
structure Index (F : EnrichedFunctor (Cochains k) Q (RightModule k C))
    (_R : ∀ x : Q, ModuleReplacement (F.obj x)) : Type u where
  /-- The original object of the source DG category. -/
  obj : Q

/-- The cochain complex of pairs of compatible homogeneous maps. -/
abbrev hom (x y : Index F R) := CompatiblePair.complex
  (F.map x.obj y.obj ≫ homPrecompose (R x.obj).augmentation (F.obj y.obj))
  (homPostcompose (R x.obj).module (R y.obj).augmentation)

/-- Precomposition acts on homogeneous maps by the augmentation's closed cycle. -/
theorem homPrecompose_apply {A B T : RightModule k C} (q : A ⟶ B) {n : ℤ} (a : DGHom k n B T) :
    ((homPrecompose q T).f n).hom a = dgComp k (moduleCycle q) a (zero_add n) := by
  let g := dgClosedHomOf k (moduleCycle q) (DGFunctor.homEquivDGCycles k A B q).property
  have e := eHomWhiskerRight_f_apply k g (ForgetEnrichment.of (Cochains k) T) n a
  rw [show dgClosedHom k g = moduleCycle q from dgClosedHom_dgClosedHomOf k _ _] at e
  refine Eq.trans ?_ e
  unfold homPrecompose eHomWhiskerRight moduleUnitMap
  simp [g, MonoidalCategory.tensorHom_def]
  rfl

variable {F R}

/-- The compatibility equation in homogeneous coordinates. -/
theorem hom_comm {x y : Index F R} {n : ℤ} (a : (hom F R x y).X n) :
    dgComp k (moduleCycle (R x.obj).augmentation) (F.dgMap n a.1.1) (zero_add n) =
      dgComp k a.1.2 (moduleCycle (R y.obj).augmentation) (add_zero n) := by
  rw [← homPrecompose_apply, ← homPostcompose_apply, EnrichedFunctor.dgMap_apply]
  exact a.property

/-- A pair of homogeneous maps satisfying the augmentation equation. -/
def mkHom {x y : Index F R} {n : ℤ} (a : DGHom k n x.obj y.obj)
    (b : DGHom k n (R x.obj).module (R y.obj).module)
    (h : dgComp k (moduleCycle (R x.obj).augmentation) (F.dgMap n a) (zero_add n) =
      dgComp k b (moduleCycle (R y.obj).augmentation) (add_zero n)) : (hom F R x y).X n :=
  ⟨(a, b), by
    rw [← homPrecompose_apply, ← homPostcompose_apply, EnrichedFunctor.dgMap_apply] at h
    exact h⟩

/-- The componentwise composite still commutes with the augmentations. -/
def compHom {x y z : Index F R} {p q n : ℤ} (h : p + q = n)
    (a : (hom F R x y).X p) (b : (hom F R y z).X q) : (hom F R x z).X n := by
  refine mkHom (dgComp k a.1.1 b.1.1 h) (dgComp k a.1.2 b.1.2 h) ?_
  rw [F.dgMap_dgComp, ← dgComp_assoc k _ _ _ (zero_add p) h (by omega), hom_comm a,
    dgComp_assoc k _ _ _ (add_zero p) (zero_add q) (by omega), hom_comm b,
    ← dgComp_assoc k _ _ _ h (add_zero q) (by omega)]

/-- The compatible identity pair. -/
def idHom (x : Index F R) : (hom F R x x).X 0 :=
  mkHom (dgId k x.obj) (dgId k (R x.obj).module) (by simp)

end MathlibExt.CategoryTheory.DGReplacementIndex
