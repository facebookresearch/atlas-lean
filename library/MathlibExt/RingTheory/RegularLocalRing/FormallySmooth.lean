/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Smooth.Kaehler
public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.FiniteType
import MathlibExt.RingTheory.RegularLocalRing.Kernel
import MathlibExt.RingTheory.RegularLocalRing.Smooth
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Local
import Mathlib.RingTheory.SurjectiveOnStalks
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.FieldTheory.Perfect

/-!
# Regular and smooth local rings over a field of characteristic zero

The local rings of a finite type algebra over a field `F` of characteristic zero are regular
exactly when they are formally smooth over `F` (`isRegularLocalRing_iff_formallySmooth`).

* Smooth implies regular over any field: a smooth local ring is a local ring of a smooth algebra,
  and smooth algebras over a field are regular rings.
* Regular implies smooth by the Jacobian criterion. Write the local ring as a quotient `P ⧸ I` of a
  local ring of a polynomial ring, with `m` the maximal ideal of `P` and `κ` the residue field.
  The criterion asks that `κ ⊗ I → κ ⊗ Ω[P⁄F]` be injective. This map factors through `m/m²`. The
  second factor is injective because `κ` is smooth over `F`, and the first is injective because
  `I ∩ m² ⊆ m I` for regular local rings (`inf_sq_le_mul_of_isRegularLocalRing`).

An essentially finite type domain over `F` is formally smooth at its zero ideal: its fraction
field is formally smooth over `F`, since `F` is perfect (`Algebra.FormallySmooth.of_perfectField`).
This is formal smoothness of one localization, not smoothness of an open set; for a finite type
domain it spreads to the basic open set of one nonzero element (`exists_smooth_away`).

The proof uses Mathlib's Jacobian criterion
(`Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange_residueField`) and the regularity
of smooth algebras over regular rings (`IsRegularRing.of_smooth`).

## References

* [R. Hartshorne, *Algebraic Geometry* (Chapter II, Theorem 8.8)][hartshorne1977algebraicGeometry]
  (not read; unverified), for local rings whose residue field is the base field.
-/

@[expose] public section

open IsLocalRing TensorProduct

namespace MathlibExt.RingTheory

/-- The residue field of an essentially finite type local algebra over a field of characteristic
zero is formally smooth over it. This is a corollary of the instance
`Algebra.FormallySmooth.of_perfectField`, which instance search does not find through the
definition of `ResidueField`. -/
theorem formallySmooth_residueField {F B : Type*} [Field F] [CharZero F] [CommRing B]
    [IsLocalRing B] [Algebra F B] [Algebra.EssFiniteType F B] :
    Algebra.FormallySmooth F (ResidueField B) := by
  have : Algebra.EssFiniteType F (ResidueField B) :=
    inferInstanceAs (Algebra.EssFiniteType F (B ⧸ maximalIdeal B))
  exact Algebra.FormallySmooth.of_perfectField

/-- If `P → S` is surjective with kernel `I` and `S` is formally smooth, the map
`I/I² → S ⊗ Ω[P⁄R]` is injective: a section of `P/I² → S` gives a retraction. -/
theorem kerCotangentToTensor_injective {R P S : Type*} [CommRing R] [CommRing P] [CommRing S]
    [Algebra R P] [Algebra R S] [Algebra P S] [IsScalarTower R P S]
    (hf : Function.Surjective (algebraMap P S)) [Algebra.FormallySmooth R S] :
    Function.Injective (KaehlerDifferential.kerCotangentToTensor R P S) := by
  let g := IsScalarTower.toAlgHom R P S
  have hsurj : Function.Surjective g.kerSquareLift := fun y ↦ by
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨Ideal.Quotient.mk _ x, AlgHom.kerSquareLift_mk g x⟩
  have hnil : IsNilpotent (RingHom.ker g.kerSquareLift.toRingHom) :=
    ⟨2, by rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square, Ideal.zero_eq_bot]⟩
  let σ := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R S) g.kerSquareLift hsurj hnil
  have hσ : g.kerSquareLift.comp σ = AlgHom.id R S :=
    Algebra.FormallySmooth.comp_liftOfSurjective _ _ _ _
  obtain ⟨l, hl⟩ := (retractionKerCotangentToTensorEquivSection hf).symm ⟨σ, hσ⟩
  exact Function.LeftInverse.injective (g := l) fun x ↦ congr($hl x)

-- The fraction field of an essentially finite type domain over a field of characteristic zero is
-- formally smooth over it: the instance `Algebra.FormallySmooth.of_perfectField`.
private theorem formallySmooth_fractionRing {F A : Type*} [Field F] [CharZero F] [CommRing A]
    [IsDomain A] [Algebra F A] [Algebra.EssFiniteType F A] :
    Algebra.FormallySmooth F (FractionRing A) := by
  have : Algebra.EssFiniteType F (FractionRing A) :=
    inferInstanceAs (Algebra.EssFiniteType F (Localization (nonZeroDivisors A)))
  exact Algebra.FormallySmooth.of_perfectField

/-- **Generic smoothness on a basic open.** A finite type domain over a field of characteristic
zero is smooth over it after inverting some nonzero element. -/
theorem exists_smooth_away {F A : Type*} [Field F] [CharZero F] [CommRing A] [IsDomain A]
    [Algebra F A] [Algebra.FiniteType F A] :
    ∃ f : A, f ≠ 0 ∧ Algebra.Smooth F (Localization.Away f) := by
  have : Algebra.FinitePresentation F A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hloc : IsLocalization (⊥ : Ideal A).primeCompl (FractionRing A) := by
    rw [Ideal.primeCompl_bot]
    infer_instance
  have : Algebra.FormallySmooth F (FractionRing A) := formallySmooth_fractionRing
  have : Algebra.IsSmoothAt F (⊥ : Ideal A) :=
    Algebra.FormallySmooth.of_equiv ((IsLocalization.algEquiv (⊥ : Ideal A).primeCompl
      (FractionRing A) (Localization.AtPrime (⊥ : Ideal A))).restrictScalars F)
  obtain ⟨f, hf, hsm⟩ := Algebra.IsSmoothAt.exists_notMem_smooth F (⊥ : Ideal A)
  exact ⟨f, fun h ↦ hf (by rw [h]; exact Ideal.zero_mem _), hsm⟩

/-- **Smooth local rings are regular.** A formally smooth local ring of a finite type algebra over a
field is regular: it is a local ring of a smooth algebra, obtained by inverting one element, and
smooth algebras over a field are regular rings (`IsRegularRing.of_smooth`). -/
theorem isRegularLocalRing_of_formallySmooth {F A : Type*} [Field F] [CommRing A]
    [Algebra F A] [Algebra.FiniteType F A] (p : Ideal A) [p.IsPrime]
    [Algebra.FormallySmooth F (Localization.AtPrime p)] :
    IsRegularLocalRing (Localization.AtPrime p) := by
  have : Algebra.FinitePresentation F A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.IsSmoothAt F p := ‹_›
  obtain ⟨f, hf, hsm⟩ := Algebra.IsSmoothAt.exists_notMem_smooth F p
  have : IsRegularRing (Localization.Away f) := IsRegularRing.of_smooth (R := F)
  have hdis : Disjoint (Submonoid.powers f : Set A) p :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime f).mpr hf
  let P := p.map (algebraMap A (Localization.Away f))
  have : P.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) _ p inferInstance hdis
  have hcomap : P.under A = p :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f) _ inferInstance hdis
  have h : IsLocalization (P.under A).primeCompl (Localization.AtPrime P) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Submonoid.powers f) (Localization.AtPrime P) P
  have hsub : (P.under A).primeCompl = p.primeCompl := Submonoid.ext fun x ↦ by
    rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hcomap]
  have hloc : IsLocalization p.primeCompl (Localization.AtPrime P) := hsub ▸ h
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv p.primeCompl
    (Localization.AtPrime P) (Localization.AtPrime p)).toRingEquiv

/-- **A regular quotient of a smooth regular local ring is smooth.** Over a field of characteristic
zero, let `P → B` be a surjection of regular local algebras, with `P` essentially of finite type
and formally smooth. Then `B` is formally smooth, by the Jacobian criterion. -/
private theorem formallySmooth_of_surjective {F : Type*} {P : Type*} {B : Type*} [Field F]
    [CharZero F] [CommRing P] [CommRing B] [Algebra F P] [Algebra F B] [Algebra P B]
    [IsScalarTower F P B]
    [IsRegularLocalRing P] [IsRegularLocalRing B] [Algebra.EssFiniteType F P]
    [Algebra.FormallySmooth F P] (hf : Function.Surjective (algebraMap P B)) :
    Algebra.FormallySmooth F B := by
  let κ := ResidueField B
  have : Module.Free P Ω[P⁄F] := Module.free_of_flat_of_isLocalRing
  have : Algebra.EssFiniteType F B :=
    Algebra.EssFiniteType.of_surjective (IsScalarTower.toAlgHom F P B) hf
  have : Algebra.FormallySmooth F κ := formallySmooth_residueField
  rw [Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange_residueField P hf
    (IsNoetherian.noetherian _), injective_iff_map_eq_zero]
  have hκ : Function.Surjective (algebraMap P κ) := by
    rw [IsScalarTower.algebraMap_eq P B κ]
    exact IsLocalRing.residue_surjective.comp hf
  have hmax : RingHom.ker (algebraMap P κ) = maximalIdeal P :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hκ)
  have : IsRegularLocalRing (P ⧸ RingHom.ker (algebraMap P B)) :=
    IsRegularLocalRing.of_ringEquiv (RingHom.quotientKerEquivOfSurjective hf).symm
  intro z hz
  obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective P (RingHom.ker (algebraMap P B)) κ hκ z
  have hxκ : (x : P) ∈ RingHom.ker (algebraMap P κ) := by
    rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply P B κ, RingHom.mem_ker.mp x.2, map_zero]
  have hcot : KaehlerDifferential.kerCotangentToTensor F P κ
      (Ideal.toCotangent _ ⟨x, hxκ⟩) = 0 := by
    rw [TensorProduct.mk_apply, KaehlerDifferential.cotangentComplexBaseChange_tmul,
      one_smul] at hz
    exact hz
  have hsq : (x : P) ∈ maximalIdeal P ^ 2 := by
    have h0 := kerCotangentToTensor_injective hκ (hcot.trans (map_zero _).symm)
    rw [← hmax]
    exact (Ideal.toCotangent_eq_zero _ _).mp h0
  have hmul : (x : P) ∈ maximalIdeal P • RingHom.ker (algebraMap P B) :=
    inf_sq_le_mul_of_isRegularLocalRing _ ⟨x.2, hsq⟩
  rw [← Submodule.mem_smul_top_iff] at hmul
  refine Submodule.smul_induction_on hmul (fun r hr n _ ↦ ?_) fun a b ha hb ↦ ?_
  · have hr0 : algebraMap P κ r = 0 := RingHom.mem_ker.mp (hmax ▸ hr)
    rw [TensorProduct.mk_apply, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      Algebra.smul_def, hr0, zero_mul, TensorProduct.zero_tmul]
  · rw [map_add, ha, hb, add_zero]

/-- **Regular local rings are smooth.** Over a field of characteristic zero, a regular local ring of
a finite type algebra is formally smooth: it is a quotient of a local ring of a polynomial ring. -/
theorem formallySmooth_of_isRegularLocalRing {F A : Type*} [Field F] [CharZero F] [CommRing A]
    [Algebra F A] [Algebra.FiniteType F A] (p : Ideal A) [p.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime p)] :
    Algebra.FormallySmooth F (Localization.AtPrime p) := by
  obtain ⟨n, f, hf⟩ :=
    (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := F) (S := A)).mp inferInstance
  let φ : Localization.AtPrime (p.comap f.toRingHom) →ₐ[F] Localization.AtPrime p :=
    Localization.localAlgHom _ p f rfl
  let _ : Algebra (Localization.AtPrime (p.comap f.toRingHom)) (Localization.AtPrime p) :=
    φ.toRingHom.toAlgebra
  have : IsScalarTower F (Localization.AtPrime (p.comap f.toRingHom)) (Localization.AtPrime p) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  exact formallySmooth_of_surjective (P := Localization.AtPrime (p.comap f.toRingHom))
    (RingHom.surjectiveOnStalks_of_surjective hf p inferInstance)

/-- Over a field of characteristic zero, the local rings of a finite type algebra are regular
exactly when they are formally smooth.

Source: [R. Hartshorne, *Algebraic Geometry* (Chapter II,
Theorem 8.8)][hartshorne1977algebraicGeometry] (not read; unverified), for local rings whose residue
field is the base field. -/
theorem isRegularLocalRing_iff_formallySmooth {F A : Type*} [Field F] [CharZero F] [CommRing A]
    [Algebra F A] [Algebra.FiniteType F A] (p : Ideal A) [p.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime p) ↔
      Algebra.FormallySmooth F (Localization.AtPrime p) :=
  ⟨fun _ ↦ formallySmooth_of_isRegularLocalRing (F := F) p,
    fun _ ↦ isRegularLocalRing_of_formallySmooth (F := F) p⟩

end MathlibExt.RingTheory
