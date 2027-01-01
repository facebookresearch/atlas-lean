/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RelativeWittGeneralLinearOrbits
import MathlibExt.AlgebraicGeometry.RelativeWittLatticeMatrixAction
import MathlibExt.LinearAlgebra.LocalizedLatticeFrames

/-!
# Fibers of the general linear Witt lattice orbit

Let $B$ be a complete DVR finite and totally ramified over $W(k)$, with perfect residue field
$k$ of characteristic $p$. Fix the point realization, lattice scalar extension, matrix action,
and orbit coordinates. If a loop over a perfect $k$-algebra $R$ fixes the standard lattice,
both its matrix and its inverse have entries in $W(R) \otimes_{W(k)} B$. Localization at the
uniformizer is injective, so the two integral lifts are inverse matrices. Hence two loops give
the same lattice exactly when they differ by right multiplication by a positive loop.
-/

public noncomputable section

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry RelativeWittLoopTests RelativeWittLatticeModels
open RelativeWittCoefficientDVRModels NativeGeneralLinearSchemeCoordinates
open RelativeWittGeneralLinearOrbits
open MathlibExt.LinearAlgebra LocalizedLattices
open RelativeWittLoopCorrespondences
open WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry (parameter_isRegular)
namespace MathlibExt.AlgebraicGeometry.RelativeWittOrbitFibers
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {B : Type} [CommRing B] [IsDomain B]
  [Algebra (WittVector p k) B] {pi : B} {n : ℕ} {D : ScalarExtension p k B pi n}
  (P : PointRealization B n) (A : MatrixAction p k B pi n D) (R : PerfectAlgebra p k)

omit [IsDomain B] in
private theorem integral_entries {g : GL (Fin n) (Rational p k B pi R)}
    (h : A.act R g (A.standard R) = A.standard R) :
    ∃ v : Matrix (Fin n) (Fin n) (Integral p k B R), v.map (algebraMap _ _) = g.val := by
  have he := congrArg (fun L : RelativeWittLatticeModels.Lattice p k B pi R n ↦ L.module) h
  rw [A.image] at he
  change (A.standard R).module.map (g.val.mulVecLin.restrictScalars _) = (A.standard R).module at he
  rw [A.standard_image] at he
  rw [LocalizedLatticeFrames.image_standard] at he
  have hc (j : Fin n) : g.val.col j ∈ standard _ (parameter p k B pi R) n :=
    he ▸ Submodule.subset_span (Set.mem_range_self j)
  choose v hv using fun j ↦ (hc j : ∃ x, standardMap _ _ n x = g.val.col j)
  exact ⟨fun i j ↦ v j i, Matrix.ext fun i j ↦ congrFun (hv j) i⟩

private theorem integral_of_fixes (C : CoefficientData p k B pi)
    (g : GL (Fin n) (Rational p k B pi R)) (hg : A.act R g (A.standard R) = A.standard R) :
    ∃ u : GL (Fin n) (Integral p k B R), Matrix.GeneralLinearGroup.map (algebraMap _ _) u = g := by
  have hi : A.act R g⁻¹ (A.standard R) = A.standard R := by
    conv_lhs => rhs; rw [← hg]
    rw [← A.mul, inv_mul_cancel, A.one]
  obtain ⟨v, hv⟩ := integral_entries A R hg
  obtain ⟨w, hw⟩ := integral_entries A R hi
  let f := algebraMap (Integral p k B R) (Rational p k B pi R)
  have hinj := IsLocalization.injective (Rational p k B pi R)
    (Submonoid.powers_le.mpr (parameter_isRegular C R).mem_nonZeroDivisors)
  have inj : Function.Injective (fun m : Matrix (Fin n) (Fin n) (Integral p k B R) ↦ m.map f) :=
    fun _ _ h ↦ Matrix.ext fun i j ↦ hinj (congrFun (congrFun h i) j)
  have h₁ : v * w = 1 := by
    apply inj
    change (v * w).map f = (1 : Matrix _ _ _).map f
    rw [← f.mapMatrix_apply, map_mul, f.mapMatrix_apply, f.mapMatrix_apply, hv, hw,
      ← f.mapMatrix_apply, map_one]
    exact g.val_inv
  have h₂ : w * v = 1 := by
    apply inj
    change (w * v).map f = (1 : Matrix _ _ _).map f
    rw [← f.mapMatrix_apply, map_mul, f.mapMatrix_apply, f.mapMatrix_apply, hv, hw,
      ← f.mapMatrix_apply, map_one]
    exact g.inv_val
  exact ⟨⟨v, w, h₁, h₂⟩, Units.ext hv⟩

omit [IsDomain B] in
private def loopEquiv : let _grp : GrpObj (scheme B n) := P.group
    (loopSets p k B pi (scheme B n)).obj R ≃* GL (Fin n) (Rational p k B pi R) :=
  MulEquiv.ulift.trans (P.points.app (rationalAlgebra p k B pi R)).groupIsoToMulEquiv

omit [IsDomain B] in
private def positiveEquiv : let _grp : GrpObj (scheme B n) := P.group
    (positiveSets p k B (scheme B n)).obj R ≃* GL (Fin n) (Integral p k B R) :=
  MulEquiv.ulift.trans (P.points.app (integralAlgebra p k B R)).groupIsoToMulEquiv

variable {P A R}
omit [IsDomain B] in
private theorem inclusion_matrix : let _grp : GrpObj (scheme B n) := P.group
    ∀ h : (positiveSets p k B (scheme B n)).obj R,
      loopEquiv (pi := pi) P R ((inclusion p k B pi (scheme B n)).app R h) =
        Matrix.GeneralLinearGroup.map (algebraMap _ _) (positiveEquiv P R h) := by
  intro grp h
  let f : integralAlgebra p k B R ⟶ rationalAlgebra p k B pi R :=
    CommAlgCat.ofHom (X := ↑(integralAlgebra p k B R)) (Y := ↑(rationalAlgebra p k B pi R))
      { __ := algebraMap (Integral p k B R) (Rational p k B pi R),
                       commutes' := fun _ ↦ rfl }
  exact P.points.hom.naturality_apply f h.down

variable (O : OrbitCoordinates p k B pi n P D A)

omit [IsDomain B] in
/-- **Invariance under positive loops.** Over every perfect test algebra, the orbit map $o$
satisfies $o(gh)=o(g)$ for a loop $g$ and a positive loop $h$ viewed in the loop group. Here this
identity follows from the matrix action: the integral matrix of $h$ fixes the standard lattice.
Zhu's quotient uses the same right action.

Source: [X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*
(§1.1.2, Lemma 1.3, pp. 8–9)][zhu2014affine]. -/
theorem orbit_invariant : let _grp : GrpObj (scheme B n) := P.group
    rightAction p k B pi (scheme B n) ≫ O.map = rightProjection p k B pi (scheme B n) ≫ O.map := by
  intro grp
  apply NatTrans.ext
  funext R
  apply ConcreteCategory.hom_ext
  rintro ⟨g, h⟩
  apply ULift.ext
  refine (O.normalized R _).trans (Eq.trans ?_ (O.normalized R g).symm)
  let e := loopEquiv (pi := pi) P R
  change A.act R (e (g * (inclusion p k B pi (scheme B n)).app R h)) (A.standard R) =
    A.act R (e g) (A.standard R)
  rw [map_mul, A.mul]
  exact congrArg (A.act R (e g)) ((congrArg (fun u ↦ A.act R u (A.standard R))
    (inclusion_matrix (pi := pi) (P := P) (R := R) h)).trans (A.positive_standard R _))

/-- **Equal lattices give equal quotient classes.** Let $g,h$ be loops over a perfect test
algebra $R$. If their orbit lattices agree, then $q_R(g)=q_R(h)$ for the presheaf quotient map
$q_R$, before sheafification. In Zhu's quotient setting, the argument here lifts the matrix of
$g^{-1}h$ and its inverse to the integral coefficient ring to obtain a positive loop.

Source: [X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*
(§1.1.2, Lemma 1.3, pp. 8–9)][zhu2014affine]. -/
theorem quotient_eq (C : CoefficientData p k B pi) (R : PerfectAlgebra p k)
    (g h : (loopPresheaf p k B pi n P).obj R) (heq : O.map.app R g = O.map.app R h) :
    (quotientMap p k B pi n P).app R g = (quotientMap p k B pi n P).app R h := by
  let _grp : GrpObj (scheme B n) := P.group
  let e := loopEquiv (pi := pi) P R
  have he : A.act R (e g) (A.standard R) = A.act R (e h) (A.standard R) :=
    (O.normalized R g).symm.trans ((congrArg ULift.down heq).trans (O.normalized R h))
  have hfix : A.act R ((e g)⁻¹ * e h) (A.standard R) = A.standard R := by
    rw [A.mul, ← he, ← A.mul, inv_mul_cancel, A.one]
  obtain ⟨u, hu⟩ := integral_of_fixes A R C _ hfix
  let eu := positiveEquiv P R
  let t := eu.symm u
  have htrans : g * (inclusion p k B pi (scheme B n)).app R t = h := by
    apply e.injective
    rw [map_mul]
    have ht : e ((inclusion p k B pi (scheme B n)).app R t) = (e g)⁻¹ * e h :=
      (inclusion_matrix (pi := pi) (P := P) (R := R) t).trans
        ((congrArg (Matrix.GeneralLinearGroup.map (algebraMap _ _))
          (eu.apply_symm_apply u)).trans hu)
    rw [ht, mul_inv_cancel_left]
  exact (quotient_translate p k B pi (scheme B n) R g t).symm.trans
    (congrArg ((quotientMap p k B pi n P).app R) htrans)

end MathlibExt.AlgebraicGeometry.RelativeWittOrbitFibers
