/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.POTCosections
import MathlibExt.RingTheory.Valuation.DVRDominationNoetherian
import Mathlib.RingTheory.Smooth.Field
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.Ideal.Quotient.PowTransition

/-!
# Cosection cone reduction

For an extension of complex algebras with Noetherian domain `P.Ring` and kernel `I`,
a cycle gives a conormal class represented by `f ∈ I` with `df ∈ I Ω`. If a prime of the
normal cone did not contain `fT`, a DVR dominating the corresponding local ring of the
Rees algebra would make `f` a generator of the extended ideal. If its order there is `n`,
the Euler derivation modulo the (n + 1)st power of the maximal ideal sends `f` to `n f ≠ 0`.
Yet its image lies in the maximal ideal, so the induced map on differentials kills `I Ω`.

The polynomial hypothesis supplies the Noetherian domain. The obstruction theory hypothesis
`_pot` is retained in the statement, but the chain map alone sends cycles to cycles.

Reference: Kiem--Li, *Localizing virtual cycles by cosections*,
https://arxiv.org/abs/1007.3085, Proposition 4.3 and Corollary 4.6 (not read; unverified).
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.POTCosectionLocalizationWanted

open MathlibExt.AlgebraicGeometry.AffineConeAtlas
open MathlibExt.AlgebraicGeometry.POTCosections
open IsLocalRing IsDiscreteValuationRing Polynomial
open scoped TensorProduct

-- Descend X d/dX. A polynomial relation with nonzero constant term would be a unit,
-- so one can strip off a factor X unless the multiplier z already vanishes.
private lemma euler_relation {k Q : Type} [Field k] [CommRing Q] [Algebra k Q]
    (t : Q) (ht : IsNilpotent t) (n : ℕ) (z : Q) (hz : z * t ^ n = 0)
    (p : k[X]) (hp : z * aeval t p = 0) : z * aeval t (X * derivative p) = 0 := by
  induction n generalizing p z with
  | zero => simp only [pow_zero, mul_one] at hz; rw [hz, zero_mul]
  | succ n ih =>
    by_cases h : p.coeff 0 = 0
    · have he : X * p.divX = p := by simpa [h] using p.X_mul_divX_add
      have hp' : z * t * aeval t p.divX = 0 := by
        rw [← he, map_mul, aeval_X, ← mul_assoc] at hp
        exact hp
      have hi := ih (z * t) (by rw [mul_assoc, ← pow_succ', hz]) p.divX hp'
      rw [← he, derivative_mul, derivative_X, one_mul, mul_add, map_add, mul_add,
        map_mul, aeval_X, ← mul_assoc, hp', zero_add, map_mul, aeval_X, ← mul_assoc, hi]
    · have hu : IsUnit (aeval t p) := by
        rw [← p.X_mul_divX_add, map_add, map_mul, aeval_X, aeval_C]
        have hn : IsNilpotent (t * aeval t p.divX) := by
          obtain ⟨m, hm⟩ := ht
          exact ⟨m, by rw [mul_pow, hm, zero_mul]⟩
        exact hn.isUnit_add_right_of_commute ((isUnit_iff_ne_zero.mpr h).map _) (.all _ _)
      rw [hu.mul_left_eq_zero.mp hp, zero_mul]

private lemma exists_euler (k : Type) [Field k] {Q : Type} [CommRing Q] [Algebra k Q]
    (t : Q) (ht : IsNilpotent t) (hex : ∀ y : Q, ∃ a : k, t ∣ y - algebraMap k Q a) :
    ∃ D : Derivation k Q Q, D t = t ∧ ∀ y, t ∣ D y := by
  obtain ⟨n, hn⟩ := ht
  have approx (m : ℕ) (y : Q) : ∃ p : k[X], t ^ m ∣ y - aeval t p := by
    induction m generalizing y with
    | zero => exact ⟨0, by rw [pow_zero]; exact one_dvd _⟩
    | succ m ih =>
      obtain ⟨a, r, hr⟩ := hex y
      obtain ⟨p, b, hb⟩ := ih r
      refine ⟨C a + X * p, b, ?_⟩
      rw [map_add, map_mul, aeval_C, aeval_X, ← sub_sub, hr, ← mul_sub, hb, pow_succ', mul_assoc]
  have hs : Function.Surjective (aeval t : k[X] →ₐ[k] Q) := by
    intro y
    obtain ⟨p, hp⟩ := approx n y
    rw [hn, zero_dvd_iff, sub_eq_zero] at hp
    exact ⟨p, hp.symm⟩
  let d : Derivation k k[X] k[X] := (X : k[X]) • derivative'
  have hd : ∀ p : k[X], aeval t p = 0 → aeval t (d p) = 0 := by
    intro p hp
    simpa only [one_mul, d, smul_apply, smul_eq_mul, derivative'_apply] using
      euler_relation t ⟨n, hn⟩ n 1 ((one_mul _).trans hn) p ((one_mul _).trans hp)
  refine ⟨Derivation.liftOfSurjective hs hd, ?_, ?_⟩
  · have h := Derivation.liftOfSurjective_apply hs hd X
    simpa [d, smul_eq_mul] using h
  · intro y
    obtain ⟨p, rfl⟩ := hs y
    rw [Derivation.liftOfSurjective_apply]
    change t ∣ aeval t (X * derivative p)
    rw [map_mul, aeval_X]
    exact dvd_mul_right _ _

private lemma truncated_euler {V : Type} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Algebra ℂ V] (π : V) (hπ : Irreducible π) (n : ℕ) :
    let I := maximalIdeal V ^ (n + 1)
    let t := Ideal.Quotient.mk I π
    ∃ D : Derivation ℂ (V ⧸ I) (V ⧸ I), D t = t ∧ ∀ y, t ∣ D y := by
  intro I t
  have hI : I ≤ maximalIdeal V := Ideal.pow_le_self (Nat.succ_ne_zero _)
  have hm := (irreducible_iff_uniformizer _).mp hπ
  let f : (V ⧸ I) →ₐ[ℂ] ResidueField V := Ideal.Quotient.factorₐ ℂ hI
  have hs : Function.Surjective f := Ideal.Quotient.factor_surjective hI
  have hk : IsNilpotent (RingHom.ker f.toRingHom) := by
    refine ⟨n + 1, ?_⟩
    change RingHom.ker (Ideal.Quotient.factor hI) ^ (n + 1) = ⊥
    rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow]
    exact Ideal.map_quotient_self I
  have hsm : Algebra.FormallySmooth ℂ (ResidueField V) := by
    obtain ⟨s, h⟩ := exists_isTranscendenceBasis ℂ (ResidueField V)
    have := h.isAlgebraic_field
    have : Algebra.IsSeparable (IntermediateField.adjoin ℂ (Set.range ((↑) : s → ResidueField V)))
        (ResidueField V) := Algebra.IsAlgebraic.isSeparable_of_perfectField
    exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable h.1
  let g := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id ℂ _) f hs hk
  let := g.toRingHom.toAlgebra
  have : IsScalarTower ℂ (ResidueField V) (V ⧸ I) :=
    IsScalarTower.of_algebraMap_eq fun a => (g.commutes a).symm
  have ht : IsNilpotent t := by
    refine ⟨n + 1, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    simp only [I, hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton_self]
  have hex (y : V ⧸ I) : ∃ a : ResidueField V, t ∣ y - algebraMap (ResidueField V) (V ⧸ I) a := by
    refine ⟨f y, ?_⟩
    have hz : f (y - g (f y)) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact (Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id ℂ _) f hs hk (f y)).symm
    change t ∣ y - g (f y)
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (y - g (f y))
    rw [← hr] at hz ⊢
    have hr' : r ∈ maximalIdeal V := (residue_eq_zero_iff _).mp hz
    rw [hm, Ideal.mem_span_singleton] at hr'
    exact map_dvd (Ideal.Quotient.mk I) hr'
  obtain ⟨D, hd, hdiv⟩ := exists_euler (ResidueField V) t ht hex
  exact ⟨D.restrictScalars ℂ, hd, hdiv⟩

-- At order n + 1 the Euler derivative of a nonzero element of order n is n times
-- that element. Multiplying any Euler derivative by the element gives zero.
private lemma detect_nonunit {V : Type} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Algebra ℂ V] {x : V} (hx : x ≠ 0) (hu : ¬ IsUnit x) :
    ∃ (I : Ideal V) (D : Derivation ℂ (V ⧸ I) (V ⧸ I)),
      D (Ideal.Quotient.mk I x) ≠ 0 ∧ ∀ y, Ideal.Quotient.mk I x * D y = 0 := by
  obtain ⟨π, hπ⟩ := exists_irreducible V
  obtain ⟨n, u, rfl⟩ := eq_unit_mul_pow_irreducible hx hπ
  have hn : n ≠ 0 := by
    rintro rfl
    exact hu (by simp)
  let I := maximalIdeal V ^ (n + 1)
  let q := Ideal.Quotient.mk I
  obtain ⟨D, hd, hdiv⟩ := truncated_euler π hπ n
  have hm : I = Ideal.span {π ^ (n + 1)} := by
    unfold I
    rw [(irreducible_iff_uniformizer _).mp hπ, Ideal.span_singleton_pow]
  have hpow : q π ^ n ≠ 0 := by
    rw [← map_pow, Ne, Ideal.Quotient.eq_zero_iff_mem, hm, Ideal.mem_span_singleton,
      pow_dvd_pow_iff hπ.ne_zero hπ.not_isUnit]
    exact Nat.not_succ_le_self n
  have hann (y : V ⧸ I) : q π ^ n * D y = 0 := by
    obtain ⟨a, ha⟩ := hdiv y
    have hz : q π ^ (n + 1) = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, hm]
      exact Ideal.mem_span_singleton_self _
    rw [ha, ← mul_assoc, ← pow_succ, hz, zero_mul]
  refine ⟨I, D, ?_, ?_⟩
  · have hc : IsUnit (n : V ⧸ I) := by
      simpa using (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn : (n : ℂ) ≠ 0)).map
        (algebraMap ℂ (V ⧸ I))
    change D (q (u * π ^ n)) ≠ 0
    rw [map_mul, map_pow, D.leibniz, smul_eq_mul, smul_eq_mul, hann, add_zero,
      D.leibniz_pow, hd, smul_eq_mul, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn),
      nsmul_eq_mul, Ne, (u.isUnit.map q).mul_right_eq_zero, hc.mul_right_eq_zero]
    exact hpow
  · intro y
    rw [map_mul, map_pow, mul_assoc, hann, mul_zero]

variable {B : Type} [CommRing B] [Algebra ℂ B] (P : Algebra.Extension.{0} ℂ B)

private lemma mem_smul_of_tmul_zero {R S M : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] (hs : Function.Surjective (algebraMap R S)) (a : M)
    (h : (1 : S) ⊗ₜ[R] a = 0) : a ∈ RingHom.ker (algebraMap R S) • (⊤ : Submodule R M) := by
  let e : (R ⧸ RingHom.ker (algebraMap R S)) ≃ₐ[R] S :=
    Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R S) hs
  have h' := congrArg (TensorProduct.map e.symm.toLinearMap (LinearMap.id : M →ₗ[R] M)) h
  rw [TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply, map_one, LinearMap.id_apply,
    map_zero] at h'
  rw [← Submodule.Quotient.mk_eq_zero,
    ← TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, h', map_zero]

private lemma no_generator {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (g : P.Ring →+* V) (x : P.ker) (h : P.cotangentComplex (.mk x) = 0)
    (hx : g x.val ≠ 0) (hu : ¬ IsUnit (g x.val)) (hg : ∀ y : P.ker, g x.val ∣ g y.val) : False := by
  let := (g.comp (algebraMap ℂ P.Ring)).toAlgebra
  obtain ⟨I, D, hne, hann⟩ := detect_nonunit hx hu
  let q := Ideal.Quotient.mk I
  let := (q.comp g).toAlgebra
  have : IsScalarTower ℂ P.Ring (V ⧸ I) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let d := D.compAlgebraMap P.Ring
  have hz (r : P.Ring) (hr : r ∈ P.ker) : r • d.liftKaehlerDifferential = 0 := by
    apply Derivation.liftKaehlerDifferential_unique
    ext a
    change r • d.liftKaehlerDifferential (KaehlerDifferential.D ℂ P.Ring a) = 0
    rw [Derivation.liftKaehlerDifferential_comp_D, Algebra.smul_def]
    change q (g r) * D (q (g a)) = 0
    obtain ⟨b, hb⟩ := hg ⟨r, hr⟩
    change g r = g x.val * b at hb
    rw [hb, map_mul, mul_comm (q (g x.val)), mul_assoc, hann, mul_zero]
  apply hne
  change d x.val = 0
  rw [← Derivation.liftKaehlerDifferential_comp_D]
  rw [Algebra.Extension.cotangentComplex_mk] at h
  refine Submodule.smul_induction_on (mem_smul_of_tmul_zero P.algebraMap_surjective _ h) ?_ ?_
  · intro r hr a _
    rw [map_smul]
    exact LinearMap.congr_fun (hz r hr) a
  · intro a b ha hb
    rw [map_add, ha, hb, add_zero]

-- Dominate the local ring at p, keeping a nonzero element of p a nonzero nonunit
-- and making an element outside p invertible.
private lemma dvr_at_prime {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (p : Ideal R) [p.IsPrime] {a b : R} (ha : a ≠ 0) (hap : a ∈ p) (hb : b ∉ p) :
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V)
      (g : R →+* V), g a ≠ 0 ∧ ¬ IsUnit (g a) ∧ IsUnit (g b) := by
  let A := Localization.AtPrime p
  let i := algebraMap R A
  have hia : i a ≠ 0 := (map_ne_zero_iff _
    (IsLocalization.injective A p.primeCompl_le_nonZeroDivisors)).mpr ha
  have hma : i a ∈ maximalIdeal A :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff A p a).mpr hap
  have hn : ¬ IsField A := by
    intro h
    rw [isField_iff_maximalIdeal_eq.mp h] at hma
    exact hia hma
  let K := FractionRing A
  obtain ⟨V, hv, hmem, hnon⟩ := exists_isDiscreteValuationRing_dominating_of_finite
    (K := K) (L := K) hn
  let j := (algebraMap A K).codRestrict V hmem
  refine ⟨V, inferInstance, inferInstance, hv, j.comp i, ?_, ?_, ?_⟩
  · intro hz
    exact (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hia (congrArg Subtype.val hz)
  · exact ValuationSubring.coe_mem_nonunits_iff.mp (hnon _ hma)
  · exact ((IsLocalization.AtPrime.isUnit_to_map_iff A p b).mpr hb).map j

private lemma normal_nilpotent [IsDomain P.Ring] [IsNoetherianRing P.Ring] (x : P.ker)
    (h : P.cotangentComplex (.mk x) = 0) : IsNilpotent (normalDegreeOne P x) := by
  rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
  intro q hq
  have : q.IsPrime := hq
  by_contra hmiss
  let i : reesAlgebra P.ker →ₐ[P.Ring] normalAlgebra P := Algebra.TensorProduct.includeRight
  let p := q.comap i.toRingHom
  let j := algebraMap P.Ring (reesAlgebra P.ker)
  have hx : x.val ≠ 0 := by
    intro hz
    have he : x = 0 := Subtype.ext hz
    exact hmiss (by rw [he, map_zero]; exact q.zero_mem)
  have hj : j x.val ≠ 0 := by
    intro hz
    exact hx (Polynomial.C_injective (show C x.val = C (0 : P.Ring) by
      rw [map_zero]; exact congrArg Subtype.val hz))
  have hp : j x.val ∈ p := by
    change i (algebraMap P.Ring _ x.val) ∈ q
    rw [i.commutes, IsScalarTower.algebraMap_apply P.Ring B, show algebraMap P.Ring B x.val = 0
      from x.property, map_zero]
    exact q.zero_mem
  have hb : degreeOne P x ∉ p := hmiss
  obtain ⟨V, _, _, _, g, hg, hu, hunit⟩ := dvr_at_prime p hj hp hb
  apply no_generator P (g.comp j) x h hg hu
  intro y
  have he : j y.val * degreeOne P x = j x.val * degreeOne P y := by
    apply Subtype.ext
    change C y.val * monomial 1 x.val = C x.val * monomial 1 y.val
    rw [C_mul_monomial, C_mul_monomial, mul_comm]
  change g (j x.val) ∣ g (j y.val)
  rw [← hunit.dvd_mul_right, ← map_mul, he, map_mul]
  exact dvd_mul_right _ _

variable (F : ConePresentation P)

-- Only the chain map and the cycle identity enter this step. The homology conditions
-- in `_pot` identify the intended geometric setting but are not needed for nilpotence.
private lemma cycle_nilpotent [IsDomain P.Ring] [IsNoetherianRing P.Ring] (s : Cosection F) :
    IsNilpotent (atlasHom F (bundleEquation F s)) := by
  have h := LinearMap.congr_fun F.comm s.vector
  simp only [LinearMap.comp_apply, s.cycle, map_zero] at h
  simp only [atlasHom, bundleEquation, SymmetricAlgebra.lift_ι_apply, LinearMap.add_apply,
    LinearMap.comp_apply, s.cycle, map_zero, add_zero, AlgHom.toLinearMap_apply]
  obtain ⟨x, hx⟩ := Algebra.Extension.Cotangent.mk_surjective (F.negativeMap s.vector)
  rw [← hx] at h ⊢
  exact (normal_nilpotent P x h).map Algebra.TensorProduct.includeLeft

/-- The actual intrinsic cone is supported in the cosection kernel. -/
public theorem cosection_cone_reduction
    (_polynomial : ∃ n : ℕ, Nonempty (P.Ring ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ))
    (_pot : IsObstructionTheory F) (s : Cosection F) :
    IsNilpotent (atlasHom F (bundleEquation F s)) := by
  obtain ⟨n, ⟨e⟩⟩ := _polynomial
  have : IsDomain P.Ring := MulEquiv.isDomain _ e.toRingEquiv.toMulEquiv
  have : IsNoetherianRing P.Ring :=
    isNoetherianRing_of_surjective _ _ e.symm.toRingHom e.symm.surjective
  exact cycle_nilpotent P F s

end WantedExt.AlgebraicGeometry.POTCosectionLocalizationWanted
