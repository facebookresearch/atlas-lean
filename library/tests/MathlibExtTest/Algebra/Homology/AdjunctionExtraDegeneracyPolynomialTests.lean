/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Comonad.AdjunctionExtraDegeneracy
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.NormNum


/-!
# The adjunction bar of a nonprojective polynomial residue module

The module is the residue field of F₃[X] at X = 0. The residue quotient has no
section over F₃[X]. The adjunction's extra degeneracy after restriction to F₃
lifts its unit to a nonzero bar element. In degree zero the first face cancels
outer unit insertion on that bar generator.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open CategoryTheory.SimplicialObject.Augmented
open scoped Simplicial

namespace AdjunctionExtraDegeneracyPolynomialTests

private abbrev k := ZMod 3
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev R := Polynomial k
private abbrev evaluation : R →+* k := Polynomial.evalRingHom 0
private instance : Module R k := Module.compHom k evaluation
private abbrev C := ModuleCat.{0} R
private abbrev D := ModuleCat.{0} k
private abbrev M : C := ModuleCat.of R k
private abbrev Z : C := ModuleCat.of R R
private abbrev F : C ⥤ D := ModuleCat.restrictScalars (Polynomial.C : k →+* R)
private abbrev E : D ⥤ C := ModuleCat.extendScalars (Polynomial.C : k →+* R)
private abbrev adj : E ⊣ F := ModuleCat.extendRestrictScalarsAdj (Polynomial.C : k →+* R)
private abbrev G := adj.toComonad
private abbrev P := Comonad.resolutionAugmented G M
private instance : OfNat (F.obj M) 1 := ⟨show F.obj M from (1 : M)⟩
private instance : OfNat (((SimplicialObject.const C).obj P.right).obj (op ⦋0⦌)) 1 :=
  ⟨show ((SimplicialObject.const C).obj P.right).obj (op ⦋0⦌) from (1 : M)⟩

private def residue : Z ⟶ M := ModuleCat.ofHom {
  toFun := evaluation
  map_add' := evaluation.map_add
  map_smul' := evaluation.map_mul }
private theorem residue_epi : Epi residue := (ModuleCat.epi_iff_surjective residue).2 (by
  intro a
  exact ⟨Polynomial.C a, Polynomial.eval_C⟩)
private theorem x_torsion : (Polynomial.X : R) • (1 : M) = 0 := by
  change evaluation Polynomial.X * (1 : k) = 0
  simp [evaluation]
private theorem nonsplit : ¬ ∃ s : M ⟶ Z, s ≫ residue = 𝟙 M := by
  rintro ⟨s, hs⟩
  have h := s.hom.map_smul (Polynomial.X : R) (1 : M)
  rw [x_torsion, map_zero] at h
  have hzero : (Polynomial.X : R) * s.hom (1 : M) = 0 := h.symm
  have hsone : s.hom (1 : M) = 0 :=
    (mul_eq_zero.1 hzero).resolve_left Polynomial.X_ne_zero
  have hv := ConcreteCategory.congr_hom hs (1 : M)
  change evaluation (s.hom (1 : M)) = (1 : k) at hv
  rw [hsone, map_zero] at hv
  exact zero_ne_one hv
private theorem not_projective : ¬ Projective M := by
  intro h
  let _ : Projective M := h
  let _ : Epi residue := residue_epi
  exact nonsplit ⟨Projective.factorThru (𝟙 M) residue,
    Projective.factorThru_comp (𝟙 M) residue⟩

private instance : F.PreservesEpimorphisms where
  preserves f := (ModuleCat.epi_iff_surjective (F.map f)).2
    ((ModuleCat.epi_iff_surjective f).1 inferInstance)

private theorem raw_projective (n : ℕ) : Projective (P.left.obj (op ⦋n⦌)) := by
  let V := F.obj ((Comonad.comonadPow G n).obj M)
  have hV : Projective V := ModuleCat.projective_of_free (Module.Basis.ofVectorSpace k V)
  rw [Comonad.resolutionAugmented_left, Comonad.resolutionBar_obj,
    Comonad.comonadPow_succ_obj_eq]
  exact adj.map_projective V hV
private abbrev ed := adj.resolutionExtraDegeneracy M

private def rawUnit : P.left.obj (op ⦋0⦌) := (adj.unit.app (F.obj M)).hom (1 : F.obj M)
private theorem raw_unit : (P.hom.app (op ⦋0⦌)).hom rawUnit = 1 := by
  have h := ConcreteCategory.congr_hom (adj.right_triangle_components M) (1 : F.obj M)
  change (P.hom.app (op ⦋0⦌)).hom rawUnit = (1 : M) at h
  exact h

private def twice : M ⟶ M := ModuleCat.ofHom ((2 : R) • (LinearMap.id : M →ₗ[R] M))
private theorem twice_unit : twice.hom (1 : M) = (2 : M) := by
  change evaluation (2 : R) * (1 : k) = 2
  rw [map_ofNat, mul_one]

example : ¬ Projective M := not_projective
example : ¬ ∃ s : M ⟶ Z, s ≫ residue = 𝟙 M := nonsplit

example : twice.hom (1 : M) = 2 ∧ twice ≠ 𝟙 M := by
  refine ⟨twice_unit, ?_⟩
  intro h
  have hv := ConcreteCategory.congr_hom h (1 : M)
  change twice.hom (1 : M) = 1 at hv
  rw [twice_unit] at hv
  change (2 : k) = 1 at hv
  exact (by decide : (2 : k) ≠ 1) hv

private def liftedRawUnit : P.left.obj (op ⦋0⦌) :=
  ed.s'.hom (1 : F.obj M)

private theorem liftedRawUnit_eq : liftedRawUnit = rawUnit := by
  let sectionMap : F.obj M ⟶ F.obj (P.left.obj (op ⦋0⦌)) := ed.s'
  have h : sectionMap = adj.unit.app (F.obj M) := adj.resolutionExtraDegeneracy_s' M
  exact congrArg (fun f : F.obj M ⟶ F.obj (P.left.obj (op ⦋0⦌)) => f.hom (1 : F.obj M)) h

example : Projective (P.left.obj (op ⦋1⦌)) := raw_projective 1

example : (P.hom.app (op ⦋0⦌)).hom liftedRawUnit = 1 ∧ liftedRawUnit ≠ 0 := by
  have hValue : (P.hom.app (op ⦋0⦌)).hom liftedRawUnit = 1 :=
    (congrArg (P.hom.app (op ⦋0⦌)).hom liftedRawUnit_eq).trans raw_unit
  refine ⟨hValue, ?_⟩
  intro hZero
  rw [hZero, map_zero] at hValue
  change (0 : k) = 1 at hValue
  exact zero_ne_one hValue

private abbrev BarZero := F.obj ((Comonad.comonadPow G 1).obj M)

private def barGenerator : BarZero := (adj.unit.app (F.obj M)).hom (1 : F.obj M)

example : (adj.powerUnitInsertion 0 M ≫
    F.map (Comonad.cobarEpsilonAtPos G 1 (0 : Fin 2) M)).hom barGenerator = barGenerator :=
  ConcreteCategory.congr_hom (adj.powerUnitInsertion_first_face 0 M) barGenerator

end AdjunctionExtraDegeneracyPolynomialTests
