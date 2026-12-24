/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RelativeWittCoefficientDVRModels
import Mathlib.Algebra.Module.LocalizedModule.Int
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-!
# Matrix action on relative Witt lattices

Let `B` be a complete discrete valuation ring finite and totally ramified over the Witt ring of
a perfect field of characteristic `p`. For every perfect test algebra, `parameter_isRegular`
shows that the image of the uniformizer is a non-zero-divisor in the relative Witt ring.
Given lattice scalar-extension data, `latticeMatrixAction` constructs the action of invertible
matrices over the localized ring and proves that it commutes with the supplied scalar extension.
Integral invertible matrices fix the standard lattice and preserve every bound.

Local rank calculations adapt `matrixLattice` in
`MathlibExt.AlgebraicGeometry.PeriodGroupPositionsRepresentedLattice` and `latticeMap` in
`MathlibExt.AlgebraicGeometry.MeromorphicPeriodPositionsPeriodBoundFrameIndependence`.
The latter also supplies the method of commuting integral matrices with lattice scalings.
-/

set_option autoImplicit false
noncomputable section

namespace WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry

open MathlibExt.LinearAlgebra
open LocalizedLattices
open MathlibExt.AlgebraicGeometry.RelativeWittLoopTests
open MathlibExt.AlgebraicGeometry.RelativeWittCoefficientDVRModels
open scoped TensorProduct

section Localized

variable {A : Type} [ringA : CommRing A] {r : A} {n : ℕ}

private theorem standardMap_isBaseChange (r : A) (n : ℕ) :
    IsBaseChange (FractionRing A r) (standardMap A r n) :=
  (IsBaseChange.linearMap A (FractionRing A r)).finitePow (Fin n)

-- Clear denominators of generators simultaneously, then use linearity on their span.
private theorem exists_pow_smul_mem_range {M : Type} [groupM : AddCommGroup M] [modM : Module A M]
    {f : M →ₗ[A] Ambient A r n} (hf : IsBaseChange (FractionRing A r) f)
    {P : Submodule A (Ambient A r n)} (hP : P.FG) :
    ∃ N : ℕ, ∀ v ∈ P, r ^ N • v ∈ LinearMap.range f := by
  have hloc := (isLocalizedModule_iff_isBaseChange (.powers r) (FractionRing A r) f).mpr hf
  obtain ⟨s, rfl⟩ := hP
  obtain ⟨⟨_, N, rfl⟩, h⟩ := IsLocalizedModule.exist_integer_multiples_of_finset (.powers r) f s
  refine ⟨N, ?_⟩
  change Submodule.span A (s : Set _) ≤ (LinearMap.range f).comap (r ^ N • LinearMap.id)
  exact Submodule.span_le.mpr fun v hv ↦ h v hv

-- Clear the standard generators in P and the generators of P in the standard module.
private theorem bounded_of_baseChange {P : Submodule A (Ambient A r n)} (hP : P.FG)
    (hf : IsBaseChange (FractionRing A r) P.subtype) :
    ∃ N, lower A r n N ≤ P ∧ P ≤ upper A r n N := by
  obtain ⟨i, hi⟩ := exists_pow_smul_mem_range hf (Submodule.fg_range (standardMap A r n))
  rw [Submodule.range_subtype] at hi
  obtain ⟨j, hj⟩ := exists_pow_smul_mem_range (standardMap_isBaseChange r n) hP
  refine ⟨i + j, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    change (algebraMap A (FractionRing A r) r ^ (i + j)) • v ∈ P
    rw [← map_pow, IsScalarTower.algebraMap_smul, add_comm, pow_add, mul_smul]
    exact P.smul_mem _ (hi v hv)
  · intro v hv
    refine ⟨r ^ (i + j) • v, ?_, ?_⟩
    · rw [pow_add, mul_smul]
      exact (standard A r n).smul_mem _ (hj v hv)
    · change (IsLocalization.Away.invSelf r ^ (i + j) : FractionRing A r) •
        (r ^ (i + j) • v) = v
      rw [← IsScalarTower.algebraMap_smul (FractionRing A r) (r ^ (i + j)), map_pow,
        smul_smul, mul_comm, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, one_smul]

private def standardLattice (hr : IsRegular r) (n : ℕ) : Lattice A r n := by
  have hinj := IsLocalization.injective (FractionRing A r)
    (Submonoid.powers_le.mpr hr.mem_nonZeroDivisors)
  let e : (Fin n → A) ≃ₗ[A] standard A r n :=
    LinearEquiv.ofInjective (standardMap A r n) hinj.comp_left
  have hb : IsBaseChange (FractionRing A r) (standard A r n).subtype :=
    (IsBaseChange.iff_of_equiv_comm (f := standardMap A r n) e
      (LinearEquiv.refl (FractionRing A r) _) rfl).mp (standardMap_isBaseChange r n)
  refine { module := standard A r n
           finite := Module.Finite.equiv e
           projective := Module.Projective.of_equiv' e
           rank := ?_
           full := hb.equiv.bijective
           bounded := ⟨0, by simp⟩ }
  intro x
  let b := ((Pi.basisFun A (Fin n)).map e).baseChange (Localization.AtPrime x.asIdeal)
  exact ⟨Module.Free.of_basis b, by simpa using Module.finrank_eq_card_basis b⟩

private def transform (e : Ambient A r n ≃ₗ[FractionRing A r] Ambient A r n)
    (L : Lattice A r n) : Lattice A r n := by
  let P := L.module.map (e.restrictScalars A).toLinearMap
  let q : L.module ≃ₗ[A] P := (e.restrictScalars A).submoduleMap L.module
  have hfin := Module.Finite.equiv q
  have hL : IsBaseChange (FractionRing A r) L.module.subtype :=
    IsBaseChange.of_equiv (LinearEquiv.ofBijective _ L.full) fun v ↦ by
      simp [localizationMap]
  have hP : IsBaseChange (FractionRing A r) P.subtype :=
    (IsBaseChange.iff_of_equiv_comm (f := L.module.subtype) q e rfl).mp hL
  refine { module := P
           finite := hfin
           projective := Module.Projective.of_equiv' q
           rank := ?_
           full := hP.equiv.bijective
           bounded := bounded_of_baseChange (Module.Finite.iff_fg.mp hfin) hP }
  intro x
  let qx := q.baseChange A (Localization.AtPrime x.asIdeal)
  have hfree := (L.rank x).1
  exact ⟨Module.Free.of_equiv qx, qx.finrank_eq.symm.trans (L.rank x).2⟩

private theorem map_standard (r : A) (g : GL (Fin n) A) :
    (standard A r n).map
      ((g.val.map (algebraMap A (FractionRing A r))).mulVecLin.restrictScalars A) =
        standard A r n := by
  let e := (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv
  have comm : (g.val.map (algebraMap A (FractionRing A r))).mulVecLin.restrictScalars A ∘ₗ
      standardMap A r n = (standardMap A r n) ∘ₗ e.toLinearMap := by
    apply LinearMap.ext
    intro v
    exact funext fun i ↦ ((algebraMap A (FractionRing A r)).map_mulVec g.val v i).symm
  unfold standard
  rw [← LinearMap.range_comp, comm, LinearMap.range_comp_of_range_eq_top _ e.range]

private theorem positive_bounds (g : GL (Fin n) A) (L : Lattice A r n) (N : ℕ)
    (h : IsBoundedBy A r n L N) :
    IsBoundedBy A r n (transform (Matrix.GeneralLinearGroup.toLin
      (Matrix.GeneralLinearGroup.map (algebraMap A (FractionRing A r)) g)).toLinearEquiv L) N := by
  let F := (g.val.map (algebraMap A (FractionRing A r))).mulVecLin
  have fixed (a : FractionRing A r) :
      ((standard A r n).map (scale A r n a)).map (F.restrictScalars A) =
        (standard A r n).map (scale A r n a) := by
    have comm : F.restrictScalars A ∘ₗ scale A r n a = scale A r n a ∘ₗ F.restrictScalars A :=
      LinearMap.ext fun v ↦ F.map_smul a v
    rw [← Submodule.map_comp, comm, Submodule.map_comp, map_standard]
  exact ⟨(fixed _).ge.trans (Submodule.map_mono h.1), (Submodule.map_mono h.2).trans (fixed _).le⟩

end Localized

open MathlibExt.AlgebraicGeometry.RelativeWittLatticeModels

section Coefficients

attribute [local instance] wittAlgebra

variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [fieldK : Field k]
  {B : Type} [ringB : CommRing B] [domainB : IsDomain B]
  [algB : Algebra (WittVector p k) B] {pi : B}

-- Over the Witt DVR, torsion-freeness follows by factoring every nonzero scalar into
-- a power of p and a unit. The zero test algebra needs no characteristic assumption.
private theorem witt_flat [charK : CharP k p] [perfectK : PerfectRing k p]
    (R : PerfectAlgebra p k) : Module.Flat (WittVector p k) (WittVector p R.obj) := by
  have hreg : IsRegular (p : WittVector p R.obj) := by
    apply (Commute.isRegular_iff (Commute.all _)).mpr
    apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
    intro x hx
    rcases subsingleton_or_nontrivial R.obj with h | h
    · ext i
      exact Subsingleton.elim _ _
    · have charR : CharP R.obj p := (CharP.charP_iff_prime_eq_zero hp.out).mpr R.property.1
      have perfectR : PerfectRing R.obj p := ⟨R.property.2⟩
      exact WittVector.eq_zero_of_p_mul_eq_zero x ((mul_comm _ _).trans hx)
  have htf : Module.IsTorsionFree (WittVector p k) (WittVector p R.obj) := by
    refine Module.IsTorsionFree.comap (algebraMap (WittVector p k) (WittVector p R.obj)) ?_
      (IsScalarTower.algebraMap_smul _)
    intro w hw
    obtain ⟨m, u, rfl⟩ := WittVector.exists_eq_pow_p_mul' w hw.ne_zero
    rw [map_mul, map_pow, map_natCast]
    exact (hreg.pow m).mul (u.isUnit.map _).isRegular
  infer_instance

/-- The coefficient uniformizer is regular in the relative Witt ring of every perfect test. -/
public theorem parameter_isRegular (C : CoefficientData p k B pi) (R : PerfectAlgebra p k) :
    IsRegular (parameter p k B pi R) := by
  have charK := C.residueCharacteristic
  have perfectK : PerfectRing k p := ⟨C.perfect⟩
  have flatR := witt_flat R
  apply (Commute.isRegular_iff (Commute.all _)).mpr
  change Function.Injective (LinearMap.mulLeft (WittVector p k)
    ((1 : WittVector p R.obj) ⊗ₜ[WittVector p k] pi))
  rw [LinearMap.mulLeft_tmul, LinearMap.mulLeft_one]
  exact Module.Flat.lTensor_preserves_injective_linearMap (LinearMap.mulLeft (WittVector p k) pi)
    (isRegular_iff_ne_zero.mpr C.uniformizer_nonzero).left

end Coefficients

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
  (B : Type) [CommRing B] [IsDomain B] [Algebra (WittVector p k) B] (pi : B)
  (n : ℕ)

variable (D : ScalarExtension p k B pi n)

/-- Construct actual matrix images, positive-loop stability and all map squares. -/
public def latticeMatrixAction (C : CoefficientData p k B pi) :
    MatrixAction p k B pi n D where
  act _ g L := transform (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv L
  image _ _ _ := rfl
  one R L := by
    apply LocalizedLattices.Lattice.ext
    change L.module.map
      ((1 : Matrix (Fin n) (Fin n) (Rational p k B pi R)).mulVecLin.restrictScalars
        (Integral p k B R)) = L.module
    rw [Matrix.mulVecLin_one, LinearMap.restrictScalars_id, Submodule.map_id]
  mul R g h L := by
    apply LocalizedLattices.Lattice.ext
    change L.module.map ((g.val * h.val).mulVecLin.restrictScalars (Integral p k B R)) = _
    rw [Matrix.mulVecLin_mul, LinearMap.restrictScalars_comp, Submodule.map_comp]
    rfl
  standard R := standardLattice (parameter_isRegular C R) n
  standard_image _ := rfl
  standard_naturality {R S} f := by
    apply LocalizedLattices.Lattice.ext
    apply boundedZero_eq
    apply D.bounded
    simp [IsBoundedBy, standardLattice]
  positive_standard R g :=
    LocalizedLattices.Lattice.ext _ _ _ _ _ (map_standard (parameter p k B pi R) g)
  positive_bounded R g L N h := positive_bounds g L N h
  naturality {R S} f g L := by
    apply LocalizedLattices.Lattice.ext
    rw [D.image]
    let φ := rationalMap p k B pi f
    let G := matrixTransform p k B pi S n (Matrix.GeneralLinearGroup.map φ g)
    change coordinateSpan _ _ _ _ f _ = (D.map f L).module.map G.toLinearMap
    rw [D.image, coordinateSpan, coordinateSpan, Submodule.map_span]
    apply congrArg (Submodule.span (Integral p k B S))
    ext v
    constructor
    · rintro ⟨⟨_, x, hx, rfl⟩, rfl⟩
      exact ⟨φ ∘ x, ⟨⟨x, hx⟩, rfl⟩, funext fun i ↦ (φ.map_mulVec g.val x i).symm⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨⟨_, x.val, x.property, rfl⟩, funext fun i ↦ (φ.map_mulVec g.val x.val i).symm⟩

end WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry
