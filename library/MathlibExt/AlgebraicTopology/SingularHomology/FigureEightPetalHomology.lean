/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.FigureEightPetalCover
public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.IntegralGroups
public import MathlibExt.AlgebraicTopology.EilenbergSteenrod.MayerVietorisExact
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerExcision
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerExactness
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerHomotopy
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerTheory
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-! # Integral homology coordinates of the two petals -/

public noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.OrderedTwoSetCover TopPair
namespace PetalProduct
local notation "T" => UnitAddCircle
local notation "W" => CyclicWedgeCover.base (0 : UnitAddCircle)
local notation "Z" => AddCommGrpCat.of ℤ
local notation "H" => singularHomologyℤFunctor
private abbrev E := singularHomologyIntData AddCommGrpCat.{0} Z

private def complexRound : Circle ≃ₜ (TopCat.sphere.{0} 1) := by
  let e := Complex.orthonormalBasisOneI.repr
  let f : Circle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    e.toHomeomorph.subtype fun z ↦ by
      change z ∈ Metric.sphere (0 : ℂ) 1 ↔ e z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, e.norm_map]
  exact f.trans Homeomorph.ulift.symm

def circleSphere : TopCat.of T ≅ TopCat.sphere.{0} 1 :=
  TopCat.isoOfHomeo ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).trans complexRound)

def circleClass : singularHomologyℤ 1 (TopCat.of T) ≅ Z :=
  (H 1).mapIso circleSphere ≪≫ sphereHomologyDiagonalIso Z 1 (by decide)
lemma circle_high (n : ℕ) (hn : 2 ≤ n) : IsZero (singularHomologyℤ n (TopCat.of T)) :=
  (isZero_sphereHomology_of_ne Z 1 n (by omega) (by omega)).of_iso ((H n).mapIso circleSphere)

private abbrev M (n : ℤ) := E.mayerVietorisSequence n cover
private abbrev A (n : ℤ) := (E.mayerVietorisToPiecesNatTrans n).app cover
private abbrev B (n : ℤ) := (E.mayerVietorisToUnionNatTrans n).app cover

-- Composing the first component with collapse to a point already inverts the
-- homology of the intersection. This also deals with degree zero without a sign choice.
set_option backward.isDefEq.respectTransparency false in
private lemma inter_mono (n : ℤ) : Mono (A n) := by
  let X := interFunctor.obj cover
  let U := leftFunctor.obj cover
  let h : ContractibleSpace X := overlap_contractible
  have hterm : IsIso ((E.H n).map (TopCat.isTerminalPUnit.from X)) :=
    TopPair.HomologyPretheory.isIso_map_isTerminalPUnit_from_of_contractible E X n
  have eq : A n ≫ biprod.fst ≫ (E.H n).map (TopCat.isTerminalPUnit.from U) =
      (E.H n).map (TopCat.isTerminalPUnit.from X) := by
    change biprod.lift ((E.H n).map (interToLeft.app cover)) _ ≫ biprod.fst ≫ _ = _
    rw [biprod.lift_fst_assoc, ← Functor.map_comp]; congr 1
  exact mono_of_mono_fac eq

private lemma pieces_iso (n : ℤ) (hn : n ≠ 0) : IsIso (B n) := by
  have h := HomologyTheoryData.IsExact.exact_mayerVietorisSequence E n cover
  have z : IsZero ((E.H n).obj (interFunctor.obj cover)) :=
    singularHomologyℤTheory.isZero_of_contractible n hn ((cover.left ∩ cover.right : Set W))
  let _ : Mono (A (n - 1)) := inter_mono _
  have e : (M n).map' 2 3 = 0 :=
    (h.exact 2).mono_g_iff.mp (show Mono (A (n - 1)) from inferInstance)
  let _ : Epi (B n) := (h.exact 1).epi_f_iff.mpr e
  let _ : Mono (B n) := (h.exact 0).mono_g_iff.mpr (z.eq_of_src _ _)
  exact isIso_of_mono_of_epi _

private def leftH (n : ℤ) := E.absoluteIsoOfHomotopyEquiv (X := TopCat.of T)
  (Y := leftFunctor.obj cover) petalLeft n
private def rightH (n : ℤ) := E.absoluteIsoOfHomotopyEquiv (X := TopCat.of T)
  (Y := rightFunctor.obj cover) petalRight n
set_option backward.isDefEq.respectTransparency false in
private def intSum (n : ℤ) (hn : n ≠ 0) :
    (E.H n).obj (TopCat.of T) ⊞ (E.H n).obj (TopCat.of T) ≅ (E.H n).obj (TopCat.of W) := by
  let e := @asIso _ _ _ _ (B n) (pieces_iso n hn)
  exact biprod.mapIso (leftH n) (rightH n) ≪≫ e

set_option backward.isDefEq.respectTransparency false in
private lemma int_left (n : ℤ) (hn : n ≠ 0) : biprod.inl ≫ (intSum n hn).hom =
    (E.H n).map (TopCat.ofHom (petal false)) := by
  change biprod.inl ≫ biprod.map (leftH n).hom (rightH n).hom ≫ B n = _
  rw [biprod.inl_map_assoc]
  change (leftH n).hom ≫ biprod.inl ≫
    biprod.desc ((E.H n).map (leftToSpace.app cover)) ((E.H n).map (rightToSpace.app cover)) = _
  rw [biprod.inl_desc]
  change (E.H n).map _ ≫ (E.H n).map _ = _
  rw [← Functor.map_comp]; apply congrArg; ext u; exact petalLeft_val u

set_option backward.isDefEq.respectTransparency false in
private lemma int_right (n : ℤ) (hn : n ≠ 0) : biprod.inr ≫ (intSum n hn).hom =
    (E.H n).map (TopCat.ofHom (petal true)) := by
  change biprod.inr ≫ biprod.map (leftH n).hom (rightH n).hom ≫ B n = _
  rw [biprod.inr_map_assoc]
  change (rightH n).hom ≫ biprod.inr ≫
    biprod.desc ((E.H n).map (leftToSpace.app cover)) ((E.H n).map (rightToSpace.app cover)) = _
  rw [biprod.inr_desc]
  change (E.H n).map _ ≫ (E.H n).map _ = _
  rw [← Functor.map_comp]; apply congrArg; ext u; exact petalRight_val u

private lemma conjugate {F G : TopCat.{0} ⥤ AddCommGrpCat.{0}} (e : F ≅ G) {X Y : TopCat.{0}}
    (f : X ⟶ Y) : (e.app X).inv ≫ F.map f ≫ (e.app Y).hom = G.map f := by
  change e.inv.app X ≫ F.map f ≫ e.hom.app Y = _
  rw [e.hom.naturality, Iso.inv_hom_id_app_assoc]

private abbrev compare (n : ℕ) := singularHomologyNatToIntIso.{0} AddCommGrpCat.{0} Z n

/-- **Positive-degree homology of the two-petal wedge is a direct sum.**

Let $W$ be two circles joined at one point, with the wedge topology. For every positive
degree $n$, there is an isomorphism from the direct sum of two copies of the integral
singular homology group $H_n(S^1)$ to $H_n(W)$.

Source: Derived here for the calculation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.2, Exercise 9(b), printed p. 156. -/
def petalSum (n : ℕ) (hn : n ≠ 0) : singularHomologyℤ n (TopCat.of T) ⊞
    singularHomologyℤ n (TopCat.of T) ≅ singularHomologyℤ n (TopCat.of W) :=
  biprod.mapIso ((compare n).app _).symm ((compare n).app _).symm ≪≫
    intSum n (by exact_mod_cast hn) ≪≫ (compare n).app _

set_option backward.isDefEq.respectTransparency false in
lemma petalSum_left (n : ℕ) (hn : n ≠ 0) : biprod.inl ≫ (petalSum n hn).hom =
    (H n).map (TopCat.ofHom (petal false)) := by
  change biprod.inl ≫ biprod.map _ _ ≫ (intSum _ _).hom ≫ _ = _
  rw [biprod.inl_map_assoc, ← Category.assoc biprod.inl, int_left]
  exact conjugate (compare n) (TopCat.ofHom (petal false))

set_option backward.isDefEq.respectTransparency false in
lemma petalSum_right (n : ℕ) (hn : n ≠ 0) : biprod.inr ≫ (petalSum n hn).hom =
    (H n).map (TopCat.ofHom (petal true)) := by
  change biprod.inr ≫ biprod.map _ _ ≫ (intSum _ _).hom ≫ _ = _
  rw [biprod.inr_map_assoc, ← Category.assoc biprod.inr, int_right]
  exact conjugate (compare n) (TopCat.ofHom (petal true))

-- An ordinary importer can recover the sign convention from the maps used to orient the
-- parameter circle and torus, without unfolding the proof of the sphere - product splitting.
lemma circleSphere_read (u : T) : (circleSphere.hom u).down.val =
    Complex.orthonormalBasisOneI.repr
      ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0) u : Circle) : ℂ) := by rfl

lemma circleClass_read (x : singularHomologyℤ 1 (TopCat.of T)) : circleClass.hom x =
    (sphereHomologyDiagonalIso Z 1 (by decide)).hom ((H 1).map circleSphere.hom x) := by rfl

end PetalProduct
