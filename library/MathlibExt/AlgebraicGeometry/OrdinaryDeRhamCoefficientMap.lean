/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.OrdinaryDeRhamAlgebraModels
import MathlibExt.RingTheory.Kaehler.DeRham
import MathlibExt.RingTheory.Kaehler.RingSquare

/-!
# The coefficient map for ordinary de Rham models

The map on forms is the exterior power of the induced map on Kähler differentials.
The rule for the differential on weighted wedges shows that this is a cochain map;
transport along the given model identifications then preserves the product and unit.

Sources: Stacks Project, [Tag 0FKF](https://stacks.math.columbia.edu/tag/0FKF).
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.OrdinaryDeRhamAlgebraModelsWanted

open CategoryTheory CategoryTheory.MonoidalCategory
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.RingTheory.OrdinaryDeRhamAlgebraModels
open MathlibExt.DeRhamSource.KaehlerDifferential (deRhamComplex deRhamComplex_d
  deRhamDifferential deRhamDifferential_smul_ιMulti_D)

universe u

variable {R S B C : Type u} [CommRing R] [CommRing S] [CommRing B] [CommRing C]
  [Algebra R S] [Algebra R B] [Algebra S C] [Algebra R C] [IsScalarTower R S C]

private lemma coefficientSquare {R S B C : Type*} [CommSemiring R] [CommSemiring S]
    [Semiring B] [Semiring C] [Algebra R S] [Algebra R B] [Algebra S C] [Algebra R C]
    [IsScalarTower R S C] (f : B →ₐ[R] C) :
    f.toRingHom.comp (algebraMap R B) = (algebraMap S C).comp (algebraMap R S) :=
  RingHom.ext fun r ↦ (f.commutes r).trans (IsScalarTower.algebraMap_apply R S C r)

private abbrev oneForms (S : Type u) [CommRing S] [Algebra R S] [Algebra S C] [IsScalarTower R S C]
    (f : B →ₐ[R] C) :=
  KaehlerDifferential.mapOfRingSquare R S B C (algebraMap R S) f.toRingHom
    (coefficientSquare (S := S) f)

private abbrev forms (S : Type u) [CommRing S] [Algebra R S] [Algebra S C] [IsScalarTower R S C]
    (f : B →ₐ[R] C) (n : ℕ) := ExteriorAlgebra.powMapₛₗ n f.toRingHom (oneForms S f)

private lemma forms_exact (f : B →ₐ[R] C) (n : ℕ) (b : Fin n → B) :
    forms S f n (exteriorPower.ιMulti B n fun i ↦ KaehlerDifferential.D R B (b i)) =
      exteriorPower.ιMulti C n fun i ↦ KaehlerDifferential.D S C (f (b i)) := by
  refine (ExteriorAlgebra.powMapₛₗ_ιMulti n f.toRingHom (oneForms S f) _).trans ?_
  exact congrArg (exteriorPower.ιMulti C n) (funext fun i ↦
    KaehlerDifferential.mapOfRingSquare_D R S B C (algebraMap R S) f.toRingHom
      (coefficientSquare (S := S) f) (b i))

private lemma forms_weighted (f : B →ₐ[R] C) (n : ℕ) (a : B) (b : Fin n → B) :
    forms S f n (a • exteriorPower.ιMulti B n fun i ↦ KaehlerDifferential.D R B (b i)) =
      f a • exteriorPower.ιMulti C n fun i ↦ KaehlerDifferential.D S C (f (b i)) := by
  exact ((forms S f n).map_smulₛₗ a _).trans (congrArg (f a • ·) (forms_exact (S := S) f n b))

private lemma forms_d (f : B →ₐ[R] C) (n : ℕ) (x : ⋀[B]^n (Ω[B⁄R])) :
    forms S f (n + 1) (deRhamDifferential n x) = deRhamDifferential n (forms S f n x) := by
  have gen (b : Fin (n + 1) → B) :
      forms S f (n + 1) (deRhamDifferential n (b 0 • exteriorPower.ιMulti B n
        (fun i ↦ KaehlerDifferential.D R B (b i.succ)))) =
      deRhamDifferential n (forms S f n (b 0 • exteriorPower.ιMulti B n
        (fun i ↦ KaehlerDifferential.D R B (b i.succ)))) := by
    rw [deRhamDifferential_smul_ιMulti_D n b, forms_exact (S := S) f (n + 1) b,
      forms_weighted (S := S) f n (b 0) (fun i ↦ b i.succ)]
    exact (deRhamDifferential_smul_ιMulti_D (A := S) n (fun i ↦ f (b i))).symm
  apply DFunLike.congr_fun (KaehlerDifferential.addMonoidHom_ext_ιMulti (R := R) (A := B)
    (f := (forms S f (n + 1)).toAddMonoidHom.comp (deRhamDifferential n).toAddMonoidHom)
    (g := (deRhamDifferential n).toAddMonoidHom.comp (forms S f n).toAddMonoidHom) ?_) x
  intro a v
  change forms S f (n + 1) (deRhamDifferential n _) = deRhamDifferential n (forms S f n _)
  simpa only [Fin.cons_zero, Fin.cons_succ] using gen (Fin.cons a v)

variable {D : DGAlgebra R} {E : DGAlgebra S}

private def coord (M : DeRhamAlgebraModel R B D) (n : ℕ) :
    D.X.X (n : ℤ) ≃ₗ[R] ↥(⋀[B]^n (Ω[B⁄R])) :=
  ((HomologicalComplex.Hom.isoApp M.complexIso (n : ℤ)) ≪≫ degreeIso R B n).toLinearEquiv

private lemma coord_d (M : DeRhamAlgebraModel R B D) (n : ℕ) (x : D.X.X (n : ℤ)) :
    coord M (n + 1) (D.X.d n (n + 1) x) = deRhamDifferential n (coord M n x) := by
  have h := ConcreteCategory.congr_hom (M.complexIso.hom.comm (n : ℤ) ((n + 1 : ℕ) : ℤ)) x
  have hd := (deRhamComplex R B).extend_d_eq (ComplexShape.embeddingUpIntGE 0)
    (i := n) (j := n + 1) (i' := (n : ℤ)) (j' := ((n + 1 : ℕ) : ℤ)) (by simp) (by simp)
  change (complex R B).d _ _ = (degreeIso R B n).hom ≫ _ ≫ (degreeIso R B (n + 1)).inv at hd
  rw [deRhamComplex_d] at hd
  simp only [ModuleCat.comp_apply] at h
  change (degreeIso R B (n + 1)).hom (M.complexIso.hom.f _ (D.X.d _ _ x)) = _
  rw [← h, hd]
  exact (degreeIso R B (n + 1)).toLinearEquiv.apply_symm_apply _

private lemma negativeIsZero (M : DeRhamAlgebraModel R B D) (n : ℕ) :
    Limits.IsZero (D.X.X (.negSucc n)) := by
  apply Limits.IsZero.of_iso _ (HomologicalComplex.Hom.isoApp M.complexIso (.negSucc n))
  apply (deRhamComplex R B).isZero_extend_X
  intro i
  simp

variable (M : DeRhamAlgebraModel R B D) (N : DeRhamAlgebraModel S C E) (f : B →ₐ[R] C)

private def component : ∀ i : ℤ, D.X.X i →ₛₗ[algebraMap R S] E.X.X i
  | .ofNat n =>
      { toFun := fun x ↦ (coord N n).symm (forms S f n (coord M n x))
        map_add' := fun x y ↦ by rw [(coord M n).map_add, (forms S f n).map_add, map_add]
        map_smul' := fun r x ↦ by
          rw [(coord M n).map_smul, ← IsScalarTower.algebraMap_smul B r, map_smulₛₗ]
          change (coord N n).symm (f (algebraMap R B r) • _) = _
          rw [f.commutes, IsScalarTower.algebraMap_apply R S C, IsScalarTower.algebraMap_smul,
            map_smul] }
  | .negSucc _ => 0

private lemma coord_component (n : ℕ) (x : D.X.X (n : ℤ)) :
    coord N n (component M N f n x) = forms S f n (coord M n x) :=
  (coord N n).apply_symm_apply _

private def cochainMap : D.X ⟶ restrictComplex (algebraMap R S) E :=
  CochainComplex.ofHom (fun i ↦ ModuleCat.semilinearMapAddEquiv (algebraMap R S) _ (E.X.X i)
    (component M N f i)) fun i ↦ by
    cases i with
    | negSucc n => exact (negativeIsZero M n).eq_of_src _ _
    | ofNat n =>
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply (coord N (n + 1)).injective
      change coord N (n + 1) (E.X.d n (n + 1) (component M N f n x)) =
        coord N (n + 1) (component M N f (n + 1 : ℕ) (D.X.d n (n + 1) x))
      rw [coord_d, coord_component, coord_component, coord_d, forms_d]

private lemma map_product (p q r : ℤ) (h : p + q = r) (x : D.X.X p) (y : D.X.X q) :
    component M N f r (multiplyHomogeneous D x y h) =
      multiplyHomogeneous E (component M N f p x) (component M N f q y) h := by
  subst r
  cases p with
  | negSucc p =>
    have hx : x = 0 := (ModuleCat.subsingleton_of_isZero (negativeIsZero M p)).elim _ _
    simp [hx, multiplyHomogeneous]
  | ofNat p =>
    cases q with
    | negSucc q =>
      have hy : y = 0 := (ModuleCat.subsingleton_of_isZero (negativeIsZero M q)).elim _ _
      simp [hy, multiplyHomogeneous]
    | ofNat q =>
      apply (coord N (p + q)).injective
      change coord N (p + q) (component M N f (p + q : ℕ) _) = _
      rw [coord_component]
      have prod (A T : Type u) [CommRing A] [CommRing T] [Algebra A T] {F : DGAlgebra A}
          (P : DeRhamAlgebraModel A T F) (a : F.X.X (p : ℤ)) (b : F.X.X (q : ℤ)) :
          coord P (p + q) (multiplyHomogeneous F a b (by omega)) =
            wedge A T p q (coord P p a) (coord P q b) := P.product p q a b
      rw [prod R B M, prod S C N]
      calc
        _ = wedge S C p q (forms S f p (coord M p x)) (forms S f q (coord M q y)) :=
          Subtype.ext (map_mul (ExteriorAlgebra.mapₛₗ f.toRingHom (oneForms S f)) _ _)
        _ = _ := congrArg₂ (wedge S C p q) (coord_component M N f p x).symm
          (coord_component M N f q y).symm

private lemma map_unit (x : (𝟙_ (MathlibExt.CategoryTheory.DGModelContracts.Cochains R)).X 0) :
    component M N f 0 ((MonObj.one (X := D.X)).f 0 x) =
      (MonObj.one (X := E.X)).f 0 (scalarUnit (algebraMap R S (unitScalar x))) := by
  apply (coord N 0).injective
  refine (coord_component M N f 0 ((MonObj.one (X := D.X)).f 0 x)).trans ?_
  refine (congrArg (forms S f 0) (M.unit x)).trans (Eq.trans ?_ (N.unit _).symm)
  have hu (s : S) : unitScalar (scalarUnit s) = s :=
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (𝟙_ (ModuleCat.{u} S))).toLinearEquiv.apply_symm_apply s
  apply (exteriorPower.zeroEquiv C _).injective
  rw [hu, LinearEquiv.apply_symm_apply, exteriorPower.zeroEquiv_symm_apply,
    (forms S f 0).map_smulₛₗ, ExteriorAlgebra.powMapₛₗ_ιMulti 0 f.toRingHom (oneForms S f),
    map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
  exact (f.commutes _).trans (IsScalarTower.algebraMap_apply R S C _)

/-- Construct the fixed coefficient-changing algebra map on all source generators. -/
public def ordinary_deRham_coefficient_map (R S B C : Type u)
    [CommRing R] [CommRing S] [CommRing B] [CommRing C]
    [Algebra R S] [Algebra R B] [Algebra S C] [Algebra R C] [IsScalarTower R S C]
    (D : DGAlgebra R) (E : DGAlgebra S)
    (M : DeRhamAlgebraModel R B D) (N : DeRhamAlgebraModel S C E) (f : B →ₐ[R] C) :
  CoefficientMap R S B C M N f where
  map := cochainMap M N f
  product := map_product M N f
  unit := map_unit M N f
  generator p b := by
    apply (coord N p).injective
    change coord N p (component M N f p ((coord M p).symm _)) = coord N p ((coord N p).symm _)
    rw [coord_component M N f p, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact forms_weighted (S := S) f p (b 0) (fun i ↦ b i.succ)

end WantedExt.AlgebraicGeometry.OrdinaryDeRhamAlgebraModelsWanted
