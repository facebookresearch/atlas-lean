/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SmallEtaleGeometricTrace
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalRing.Length
import MathlibExt.RingTheory.Length.Exact

/-!
# Local lengths in a geometric fibre of a finite field extension

The diagonal of the separable subextension cuts out an open neighbourhood of
each lift. The remaining purely inseparable extension gives a one-point scheme
whose local ring retains the entire inseparable degree.
-/

public section

namespace MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.SmallEtaleGeometricTrace
open scoped TensorProduct ENat

variable {k K L Ω : Type} [Field k] [Field K] [Field L] [Field Ω]

/-- For a finite separable extension of fields, the map on spectra is étale by
`Algebra.FormallyEtale.of_isSeparable` and finite presentation over the base field. -/
theorem etaleSpecOfSeparable (k L : Type) [Field k] [Field L] [Algebra k L]
    [Module.Finite k L] [Algebra.IsSeparable k L] : Etale (Spec.algebraMap k L) := by
  let := Algebra.FormallyEtale.of_isSeparable k L
  let : Algebra.FinitePresentation k L :=
    (Algebra.FinitePresentation.of_finiteType (R := k) (A := L)).mp inferInstance
  let : Algebra.Etale k L := {}
  apply (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
  exact RingHom.etale_algebraMap.mpr inferInstance

/-- Given morphisms to a scheme étale over a base, the fibre product over the
intermediate scheme embeds openly into the fibre product over the base.
This is the base change of the diagonal in `pullback_map_diagonal_isPullback`. -/
theorem openImmersionOfEtaleBase {X Y T B : Scheme.{0}} (a : X ⟶ T) (b : Y ⟶ T)
    (i : T ⟶ B) [Etale i] {f : X ⟶ B} {g : Y ⟶ B} (ha : a ≫ i = f) (hb : b ≫ i = g) :
    IsOpenImmersion (pullback.map a b f g (𝟙 _) (𝟙 _) i
      (by simpa using ha) (by simpa using hb)) := by
  subst f g
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (pullback_map_diagonal_isPullback a b i) inferInstance

private theorem pureLength [Algebra K L] [Algebra K Ω] [IsPurelyInseparable K L]
    [Module.Finite K L] [IsAlgClosed Ω] (x : PrimeSpectrum (Ω ⊗[K] L)) :
    let R := (Spec (.of (Ω ⊗[K] L))).presheaf.stalk x
    Module.length R R = Module.finrank K L := by
  let A := Ω ⊗[K] L
  have : Subsingleton (PrimeSpectrum A) :=
    (PrimeSpectrum.isHomeomorph_comap_of_isPurelyInseparable K L Ω).injective.subsingleton
  have : Subsingleton (MaximalSpectrum A) := MaximalSpectrum.toPrimeSpectrum_injective.subsingleton
  have : IsLocalRing A := .of_singleton_maximalSpectrum
  let e : A ≃ₐ[A] Localization.AtPrime x.asIdeal :=
    IsLocalization.atUnits A x.asIdeal.primeCompl (by
      intro y hy
      apply IsLocalRing.notMem_maximalIdeal.mp
      rw [← Ring.KrullDimLE.eq_maximalIdeal_of_isPrime x.asIdeal]
      exact hy)
  have hr : Module.finrank Ω (IsLocalRing.ResidueField A) = 1 :=
    Module.finrank_of_bijective_algebraMap IsAlgClosed.algebraMap_bijective_of_isIntegral
  have h := IsLocalRing.length_restrictScalars Ω A A
  rw [Module.length_eq_finrank Ω A,
    ← Module.length_eq_of_surjective (M := IsLocalRing.ResidueField A)
      (IsLocalRing.residue_surjective (R := Ω)),
    Module.length_eq_finrank Ω (IsLocalRing.ResidueField A),
    hr, Nat.cast_one, mul_one] at h
  change (Module.finrank Ω (Ω ⊗[K] L) : ℕ∞) = _ at h
  rw [Module.finrank_baseChange] at h
  exact (Module.length_self_eq_of_ringEquiv _
    (Spec.stalkIso (.of A) x).commRingCatIsoToRingEquiv).trans
      ((Module.length_self_eq_of_ringEquiv _ e.toRingEquiv).symm.trans h.symm)

private theorem lengthOverPure [Algebra K L] [IsPurelyInseparable K L]
    [Module.Finite K L] [IsAlgClosed Ω] (a : Spec (.of Ω) ⟶ Spec (.of K))
    (x : ↥(pullback (Spec.algebraMap K L) a)) :
    let R := (pullback (Spec.algebraMap K L) a).presheaf.stalk x
    Module.length R R = Module.finrank K L := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective a
  let : Algebra K Ω := φ.hom.toAlgebra
  let e := pullbackSymmetry (Spec.algebraMap K L) (Spec.algebraMap K Ω) ≪≫ pullbackSpecIso K Ω L
  exact (Module.length_self_eq_of_ringEquiv _
    (asIso (e.hom.stalkMap x)).commRingCatIsoToRingEquiv).symm.trans (pureLength (e.hom x))

/-- At every lift of a geometric point with algebraically closed field Ω through the
spectrum map of a finite field extension L/k, the geometric multiplicity equals
the inseparable degree of L/k. -/
theorem fieldFibreMultiplicity (k L : Type) [Field k] [Field L] [Algebra k L]
    [Module.Finite k L] [IsFinite (Spec.algebraMap k L)] [IsAlgClosed Ω]
    (p : Spec (.of Ω) ⟶ Spec (.of k)) (s : Lifts (Spec.algebraMap k L) p) :
    fibreMultiplicity (Spec.algebraMap k L) p s = Field.finInsepDegree k L := by
  let K := separableClosure k L
  let a := Spec.algebraMap K L
  let i := Spec.algebraMap k K
  have : Etale i := etaleSpecOfSeparable k K
  have ha : a ≫ i = Spec.algebraMap k L := by
    simp only [a, i, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]
  let t := s.val ≫ a
  have ht : t ≫ i = p := by simp only [t, Category.assoc, ha, s.property]
  let u := pullback.map a t (Spec.algebraMap k L) p (𝟙 _) (𝟙 _) i
    (by simpa using ha) (by simpa using ht)
  have : IsOpenImmersion u := openImmersionOfEtaleBase a t i ha ht
  let z := pullback.lift s.val (𝟙 (Spec (.of Ω))) (show s.val ≫ a = 𝟙 _ ≫ t by simp [t])
  have hz : pullback.lift s.val (𝟙 _) (by simpa using s.property) = z ≫ u := by
    apply pullback.hom_ext <;> simp [z, u]
  unfold fibreMultiplicity
  rw [hz]
  have h := (Module.length_self_eq_of_ringEquiv _
    (asIso (u.stalkMap (z default))).commRingCatIsoToRingEquiv).trans (lengthOverPure t (z default))
  exact (congrArg ENat.toNat h).trans (ENat.toNat_natCast _)

end MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing
