/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.FGProjectiveCat.Basic
import MathlibExt.CategoryTheory.ExactCategory.ExactFunctor
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Data.Matrix.Basis
meta import Mathlib.Tactic.NormNum

/-!
# Finite projective split sequences over a noncommutative ring

The regular module over M₂(ℤ) and its rank-two product are finite projective. Their coordinate
inclusion/projection sequence has an explicit splitting and is admissible in the split exact
category. The fully faithful inclusion into all modules is exact and sends it to a short exact
sequence with the original coordinates.

Right multiplication by E₀₁ is a genuine left-linear map. It takes E₁₀ to E₁₁; left
multiplication would give E₀₀. The tests also consume binary biproduct and essentially-small
instances, without asserting categorical projectivity inside the finite-projective category.
-/

set_option autoImplicit false
noncomputable section

universe w

open CategoryTheory CategoryTheory.Limits CategoryTheory.ExactCategory

namespace MathlibExtTest.FiniteProjectiveSplit

private abbrev R := Matrix (Fin 2) (Fin 2) ℤ
private abbrev A := FGProjectiveCat.of (R := R) R
private abbrev B := FGProjectiveCat.of (R := R) (R × R)
private abbrev F : FGProjectiveCat R ⥤ ModuleCat R := FGProjectiveCat.toModuleCat

private abbrev includeFirst : A ⟶ B :=
  FGProjectiveCat.ofHom (LinearMap.inl R R R)
private abbrev projectSecond : B ⟶ A :=
  FGProjectiveCat.ofHom (LinearMap.snd R R R)
private abbrev retractFirst : B ⟶ A :=
  FGProjectiveCat.ofHom (LinearMap.fst R R R)
private abbrev includeSecond : A ⟶ B :=
  FGProjectiveCat.ofHom (LinearMap.inr R R R)

private abbrev sequence : ShortComplex (FGProjectiveCat R) :=
  ShortComplex.mk includeFirst projectSecond (by
    apply FGProjectiveCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl)

private abbrev splitting : sequence.Splitting where
  r := retractFirst
  s := includeSecond
  f_r := by
    apply FGProjectiveCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  s_g := by
    apply FGProjectiveCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  id := by
    apply FGProjectiveCat.hom_ext
    apply LinearMap.ext
    intro x
    change (x.1 + 0, 0 + x.2) = x
    exact Prod.ext (add_zero _) (zero_add _)

private instance : F.IsExact :=
  ExactCategory.isExact_splitSource F

private lemma admissible : IsAdmissibleExact sequence :=
  ExactCategory.isAdmissibleExact_of_splitting splitting

private abbrev e01 : R := Matrix.single 0 1 1
private abbrev e10 : R := Matrix.single 1 0 1
private abbrev e11 : R := Matrix.single 1 1 1
private abbrev e00 : R := Matrix.single 0 0 1

private abbrev rightE01Linear : R →ₗ[R] R where
  toFun x := x * e01
  map_add' x y := add_mul x y e01
  map_smul' r x := mul_assoc r x e01

private abbrev rightE01 : A ⟶ A := FGProjectiveCat.ofHom rightE01Linear

private lemma right_product : e10 * e01 = e11 := by
  simp only [e10, e01, e11, Matrix.single_mul_single_same, one_mul]

private lemma reversed_product : e01 * e10 = e00 := by
  simp only [e10, e01, e00, Matrix.single_mul_single_same, one_mul]

private lemma e11_ne_e00 : e11 ≠ e00 := by
  intro h
  have hv := congrArg (fun m : R => m 1 1) h
  norm_num [e11, e00, Matrix.single] at hv

example : Module.Finite R A := inferInstance

example : Module.Projective R A := inferInstance

example : Module.Finite R B := inferInstance

example : Module.Projective R B := inferInstance

example : HasBinaryBiproducts (FGProjectiveCat R) := inferInstance

example : EssentiallySmall.{0} (FGProjectiveCat R) := inferInstance

example : Projective (F.obj A) := by
  change Projective (ModuleCat.of R R)
  exact ModuleCat.projective_of_free (Module.Basis.singleton Unit R)

example : IsAdmissibleExact sequence := admissible

example : sequence.ShortExact := splitting.shortExact

example : F.IsExact := inferInstance

example : IsAdmissibleExact (sequence.map F) :=
  CategoryTheory.Functor.map_admissibleExact F sequence admissible

example : (sequence.map F).ShortExact := (splitting.map F).shortExact

example (x : R) : includeFirst.hom.hom x = (x, 0) := rfl

example (x y : R) : projectSecond.hom.hom (x, y) = y := rfl

example (x y : R) : retractFirst.hom.hom (x, y) = x := rfl

example (x : R) : includeSecond.hom.hom x = (0, x) := rfl

example : (F.map rightE01).hom e10 = e11 := right_product

example : (F.map rightE01).hom e10 ≠ e01 * e10 := by
  change e10 * e01 ≠ e01 * e10
  rw [right_product, reversed_product]
  exact e11_ne_e00

example : (sequence.map F).f.hom e10 = (e10, 0) := rfl

example : (sequence.map F).g.hom (e01, e10) = e10 := rfl

example : (𝟭 (ModuleCat R)).IsExact :=
  (CategoryTheory.Functor.isExact_iff_preservesFiniteLimits_and_colimits _).mpr
    ⟨inferInstance, inferInstance⟩

example : (𝟭 (ModuleCat.{w} R)).IsExact ↔
    CategoryTheory.exactFunctor (ModuleCat.{w} R) (ModuleCat.{w} R)
      (𝟭 (ModuleCat.{w} R)) := by
  exact CategoryTheory.Functor.isExact_iff_exactFunctor
    (C := ModuleCat.{w} R) (D := ModuleCat.{w} R) (𝟭 (ModuleCat.{w} R))

end MathlibExtTest.FiniteProjectiveSplit

namespace MathlibExtTest.FiniteProjectiveSplit

/-!
# Nonidentity base change of the split matrix sequence

The admissible pushout of the first inclusion along right multiplication
by `E₀₁` has the coordinates `(a,b) ↦ (a·E₀₁,b)` on the old middle term.
The admissible pullback of the second projection has the coordinates
`(a,b) ↦ (a,b·E₀₁)` into the old middle term. The two objects and their
admissibility witnesses are chosen from the split exact structure's axioms.
Their coordinate isomorphisms are proved from the respective universal
properties, with the original complement coordinate unchanged.
-/

private abbrev pushMiddle : B ⟶ B :=
  FGProjectiveCat.ofHom (rightE01Linear.prodMap (LinearMap.id : R →ₗ[R] R))

private abbrev pullMiddle : B ⟶ B :=
  FGProjectiveCat.ofHom ((LinearMap.id : R →ₗ[R] R).prodMap rightE01Linear)

private structure AdmissiblePushoutData where
  point : FGProjectiveCat R
  newInclusion : A ⟶ point
  oldMiddle : B ⟶ point
  square : IsPushout rightE01 includeFirst newInclusion oldMiddle
  admissible : IsAdmissibleMono newInclusion

private lemma admissiblePushout_exists : Nonempty AdmissiblePushoutData := by
  obtain ⟨P, inl, inr, h, hi⟩ := ExactCategory.admissibleMono_pushout A B includeFirst
    (ExactCategory.isAdmissibleMono_f admissible) A rightE01
  exact ⟨⟨P, inl, inr, h, hi⟩⟩

private noncomputable def pushed : AdmissiblePushoutData :=
  Classical.choice admissiblePushout_exists

private lemma pushCoordinate_comm : rightE01 ≫ includeFirst = includeFirst ≫ pushMiddle := by
  apply FGProjectiveCat.hom_ext
  apply LinearMap.ext
  intro a
  rfl

private noncomputable def pushCoordinates : pushed.point ⟶ B :=
  pushed.square.desc includeFirst pushMiddle pushCoordinate_comm

private lemma pushCoordinates_inclusion :
    pushed.newInclusion ≫ pushCoordinates = includeFirst :=
  pushed.square.inl_desc includeFirst pushMiddle pushCoordinate_comm

private lemma pushCoordinates_middle :
    pushed.oldMiddle ≫ pushCoordinates = pushMiddle :=
  pushed.square.inr_desc includeFirst pushMiddle pushCoordinate_comm

private abbrev pushCoordinatesInverse : B ⟶ pushed.point :=
  retractFirst ≫ pushed.newInclusion + projectSecond ≫ includeSecond ≫ pushed.oldMiddle

private lemma pushCoordinatesInverse_inclusion :
    includeFirst ≫ pushCoordinatesInverse = pushed.newInclusion := by
  apply FGProjectiveCat.hom_ext
  apply LinearMap.ext
  intro a
  change pushed.newInclusion.hom.hom a + pushed.oldMiddle.hom.hom 0 =
    pushed.newInclusion.hom.hom a
  rw [map_zero, add_zero]

private lemma pushCoordinatesInverse_middle :
    pushMiddle ≫ pushCoordinatesInverse = pushed.oldMiddle := by
  apply FGProjectiveCat.hom_ext
  apply LinearMap.ext
  rintro ⟨a, b⟩
  have ha : pushed.newInclusion.hom.hom (rightE01Linear a) =
      pushed.oldMiddle.hom.hom (a, 0) :=
    congrArg (fun f : A ⟶ pushed.point => f.hom.hom a) pushed.square.w
  change pushed.newInclusion.hom.hom (rightE01Linear a) +
      pushed.oldMiddle.hom.hom (0, b) = pushed.oldMiddle.hom.hom (a, b)
  rw [ha]
  calc
    _ = pushed.oldMiddle.hom.hom ((a, 0) + (0, b)) := (map_add _ _ _).symm
    _ = pushed.oldMiddle.hom.hom (a, b) := by
      change pushed.oldMiddle.hom.hom (a + 0, 0 + b) = pushed.oldMiddle.hom.hom (a, b)
      rw [add_zero, zero_add]

private noncomputable def pushCoordinateIso : pushed.point ≅ B where
  hom := pushCoordinates
  inv := pushCoordinatesInverse
  hom_inv_id := by
    apply pushed.square.hom_ext
    · calc
        _ = (pushed.newInclusion ≫ pushCoordinates) ≫ pushCoordinatesInverse :=
          (Category.assoc _ _ _).symm
        _ = includeFirst ≫ pushCoordinatesInverse :=
          congrArg (fun f => f ≫ pushCoordinatesInverse) pushCoordinates_inclusion
        _ = pushed.newInclusion := pushCoordinatesInverse_inclusion
        _ = pushed.newInclusion ≫ 𝟙 pushed.point := (Category.comp_id _).symm
    · calc
        _ = (pushed.oldMiddle ≫ pushCoordinates) ≫ pushCoordinatesInverse :=
          (Category.assoc _ _ _).symm
        _ = pushMiddle ≫ pushCoordinatesInverse :=
          congrArg (fun f => f ≫ pushCoordinatesInverse) pushCoordinates_middle
        _ = pushed.oldMiddle := pushCoordinatesInverse_middle
        _ = pushed.oldMiddle ≫ 𝟙 pushed.point := (Category.comp_id _).symm
  inv_hom_id := by
    apply FGProjectiveCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a, b⟩
    have ha : pushCoordinates.hom.hom (pushed.newInclusion.hom.hom a) = (a, 0) :=
      congrArg (fun f : A ⟶ B => f.hom.hom a) pushCoordinates_inclusion
    have hb : pushCoordinates.hom.hom (pushed.oldMiddle.hom.hom (0, b)) =
        (rightE01Linear 0, b) :=
      congrArg (fun f : B ⟶ B => f.hom.hom (0, b)) pushCoordinates_middle
    change pushCoordinates.hom.hom (pushed.newInclusion.hom.hom a +
      pushed.oldMiddle.hom.hom (0, b)) = (a, b)
    rw [map_add, ha, hb, map_zero]
    change (a + 0, 0 + b) = (a, b)
    exact Prod.ext (add_zero _) (zero_add _)

private structure AdmissiblePullbackData where
  point : FGProjectiveCat R
  newProjection : point ⟶ A
  oldMiddle : point ⟶ B
  square : IsPullback newProjection oldMiddle rightE01 projectSecond
  admissible : IsAdmissibleEpi newProjection

private lemma admissiblePullback_exists : Nonempty AdmissiblePullbackData := by
  obtain ⟨P, fst, snd, h, hp⟩ := ExactCategory.admissibleEpi_pullback B A projectSecond
    (ExactCategory.isAdmissibleEpi_g admissible) A rightE01
  exact ⟨⟨P, fst, snd, h, hp⟩⟩

private noncomputable def pulled : AdmissiblePullbackData :=
  Classical.choice admissiblePullback_exists

private lemma pullCoordinate_comm : projectSecond ≫ rightE01 = pullMiddle ≫ projectSecond := by
  apply FGProjectiveCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

private noncomputable def pullCoordinatesInverse : B ⟶ pulled.point :=
  pulled.square.lift projectSecond pullMiddle pullCoordinate_comm

private lemma pullCoordinatesInverse_projection :
    pullCoordinatesInverse ≫ pulled.newProjection = projectSecond :=
  pulled.square.lift_fst projectSecond pullMiddle pullCoordinate_comm

private lemma pullCoordinatesInverse_middle :
    pullCoordinatesInverse ≫ pulled.oldMiddle = pullMiddle :=
  pulled.square.lift_snd projectSecond pullMiddle pullCoordinate_comm

private abbrev pullCoordinates : pulled.point ⟶ B :=
  (pulled.oldMiddle ≫ retractFirst) ≫ includeFirst + pulled.newProjection ≫ includeSecond

private lemma pullCoordinates_projection :
    pullCoordinates ≫ projectSecond = pulled.newProjection := by
  apply FGProjectiveCat.hom_ext
  apply LinearMap.ext
  intro x
  change 0 + pulled.newProjection.hom.hom x = pulled.newProjection.hom.hom x
  exact zero_add _

private lemma pullCoordinates_middle : pullCoordinates ≫ pullMiddle = pulled.oldMiddle := by
  apply FGProjectiveCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx : rightE01Linear (pulled.newProjection.hom.hom x) =
      (pulled.oldMiddle.hom.hom x).2 :=
    congrArg (fun f : pulled.point ⟶ A => f.hom.hom x) pulled.square.w
  change ((pulled.oldMiddle.hom.hom x).1 + 0,
      rightE01Linear (0 + pulled.newProjection.hom.hom x)) = pulled.oldMiddle.hom.hom x
  rw [add_zero, zero_add]
  exact Prod.ext rfl hx

private noncomputable def pullCoordinateIso : pulled.point ≅ B where
  hom := pullCoordinates
  inv := pullCoordinatesInverse
  hom_inv_id := by
    apply pulled.square.hom_ext
    · calc
        _ = pullCoordinates ≫ (pullCoordinatesInverse ≫ pulled.newProjection) :=
          Category.assoc _ _ _
        _ = pullCoordinates ≫ projectSecond :=
          congrArg (fun f => pullCoordinates ≫ f) pullCoordinatesInverse_projection
        _ = pulled.newProjection := pullCoordinates_projection
        _ = 𝟙 pulled.point ≫ pulled.newProjection := (Category.id_comp _).symm
    · calc
        _ = pullCoordinates ≫ (pullCoordinatesInverse ≫ pulled.oldMiddle) :=
          Category.assoc _ _ _
        _ = pullCoordinates ≫ pullMiddle :=
          congrArg (fun f => pullCoordinates ≫ f) pullCoordinatesInverse_middle
        _ = pulled.oldMiddle := pullCoordinates_middle
        _ = 𝟙 pulled.point ≫ pulled.oldMiddle := (Category.id_comp _).symm
  inv_hom_id := by
    apply FGProjectiveCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a, b⟩
    have hp : pulled.newProjection.hom.hom (pullCoordinatesInverse.hom.hom (a, b)) = b :=
      congrArg (fun f : B ⟶ A => f.hom.hom (a, b)) pullCoordinatesInverse_projection
    have hm : pulled.oldMiddle.hom.hom (pullCoordinatesInverse.hom.hom (a, b)) =
        (a, rightE01Linear b) :=
      congrArg (fun f : B ⟶ B => f.hom.hom (a, b)) pullCoordinatesInverse_middle
    change ((pulled.oldMiddle.hom.hom (pullCoordinatesInverse.hom.hom (a, b))).1, 0) +
      (0, pulled.newProjection.hom.hom (pullCoordinatesInverse.hom.hom (a, b))) = (a, b)
    rw [hm, hp]
    change (a + 0, 0 + b) = (a, b)
    exact Prod.ext (add_zero _) (zero_add _)

example : IsAdmissibleMono pushed.newInclusion := pushed.admissible

example : IsAdmissibleEpi pulled.newProjection := pulled.admissible

example : (F.map (pushed.oldMiddle ≫ pushCoordinateIso.hom)).hom (e10, e00) =
    (e11, e00) := by
  change (pushed.oldMiddle ≫ pushCoordinates).hom.hom (e10, e00) = (e11, e00)
  rw [pushCoordinates_middle]
  change (e10 * e01, e00) = (e11, e00)
  exact Prod.ext right_product rfl

example : (F.map (pullCoordinateIso.inv ≫ pulled.oldMiddle)).hom (e00, e10) =
    (e00, e11) := by
  change (pullCoordinatesInverse ≫ pulled.oldMiddle).hom.hom (e00, e10) = (e00, e11)
  rw [pullCoordinatesInverse_middle]
  change (e00, e10 * e01) = (e00, e11)
  exact Prod.ext rfl right_product

end MathlibExtTest.FiniteProjectiveSplit
