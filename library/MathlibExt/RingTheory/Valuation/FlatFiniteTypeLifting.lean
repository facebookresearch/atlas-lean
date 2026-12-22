/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.ZariskisMainTheorem

/-!
# Lifting residue-field points of flat algebras over a valuation ring

First pass to a domain by flat going down. A Noether normalization of its special fibre lifts to
an injective polynomial subring: a nonzero relation can be divided by a coefficient that divides
all its coefficients, so its reduction would still be nonzero. The algebra is quasi-finite over
these parameters at the specified point. Zariski's main theorem identifies a neighbourhood there
with an open in an integral extension. Going down over the normal polynomial ring then specializes
the parameters to lifts of their residues, keeping the specified closed point.
-/

namespace ValuationRing
open IsLocalRing MvPolynomial

-- An integral domain integral over an absolutely integrally closed domain adds no elements.
private theorem onto_of_integral (R K D : Type*) [CommRing R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K]
    [CommRing D] [IsDomain D] [Algebra R D] [FaithfulSMul R D] [Algebra.IsIntegral R D] :
    Function.Surjective (algebraMap R D) := by
  let L := FractionRing D
  let σ : K →+* L := IsFractionRing.lift (A := R) (K := K)
    (g := (algebraMap D L).comp (algebraMap R D))
    ((IsFractionRing.injective D L).comp (FaithfulSMul.algebraMap_injective R D))
  let : Algebra K L := σ.toAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap R L r = σ (algebraMap R K r)
    rw [IsScalarTower.algebraMap_apply R D L]
    exact (IsFractionRing.lift_algebraMap (g := (algebraMap D L).comp (algebraMap R D)) _ _).symm
  intro x
  let z := algebraMap D L x
  have hz : IsIntegral R z := (Algebra.IsIntegral.isIntegral (R := R) x).algebraMap
  have hz' : IsIntegral K z := hz.tower_top
  let T := integralClosure K L
  obtain ⟨k, hk⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := T)).2
    (⟨z, hz'⟩ : T)
  have hk' : algebraMap K L k = z := congrArg Subtype.val hk
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algebraMap_iff (A := K) (B := L)).mp (hk' ▸ hz : IsIntegral R (algebraMap K L k)))
  refine ⟨r, IsFractionRing.injective D L ?_⟩
  rw [← IsScalarTower.algebraMap_apply R D L, IsScalarTower.algebraMap_apply R K L, hr]
  exact hk'

private theorem integral_lift (R K P C k : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K]
    [CommRing P] [IsIntegrallyClosed P] [CommRing C] [IsDomain C]
    [Algebra P C] [FaithfulSMul P C] [Algebra.IsIntegral P C] [Field k]
    (v : R →+* k) (a : P →+* R) (ha : Function.Surjective a) (b : C →+* k)
    (h : b.comp (algebraMap P C) = v.comp a) :
    ∃ s : C →+* R, s.comp (algebraMap P C) = a ∧ v.comp s = b := by
  let J := RingHom.ker b
  let p := RingHom.ker a
  -- Choose a branch through the given closed point above the lifted parameter values.
  have hp : p ≤ J.under P := by
    intro x hx
    change b (algebraMap P C x) = 0
    change a x = 0 at hx
    rw [show b (algebraMap P C x) = v (a x) from DFunLike.congr_fun h x, hx, map_zero]
  have : p.IsPrime := RingHom.ker_isPrime a
  have : J.IsPrime := RingHom.ker_isPrime b
  obtain ⟨Q, hQ, hprime, hlies⟩ := J.exists_ideal_le_liesOver_of_le (p := p) (q := J.under P) hp
  let D := C ⧸ Q
  let f := (Ideal.Quotient.mk Q).comp (algebraMap P C)
  let e : P ⧸ Q.under P ≃+* R := (Ideal.quotEquivOfEq (Q.over_def p).symm).trans
    (RingHom.quotientKerEquivOfSurjective ha)
  let g : R →+* D := (algebraMap (P ⧸ Q.under P) D).comp e.symm.toRingHom
  have hg : Function.Injective g := Ideal.algebraMap_quotient_injective.comp e.symm.injective
  have hga (x : P) : g (a x) = f x := by
    change algebraMap (P ⧸ Q.under P) D (e.symm (a x)) = _
    have he : e (Ideal.Quotient.mk _ x) = a x := rfl
    rw [← he, e.symm_apply_apply]
    rfl
  have hgint : g.IsIntegral := by
    apply RingHom.IsIntegral.tower_top a g
    rw [show g.comp a = f from RingHom.ext hga]
    exact RingHom.IsIntegral.trans (algebraMap P C) (Ideal.Quotient.mk Q)
      (Algebra.IsIntegral.isIntegral (R := P))
      ((Ideal.Quotient.mk Q).isIntegral_of_surjective Ideal.Quotient.mk_surjective)
  let : Algebra R D := g.toAlgebra
  have : FaithfulSMul R D := (faithfulSMul_iff_algebraMap_injective R D).2 hg
  have : Algebra.IsIntegral R D := ⟨hgint⟩
  let iso : R ≃+* D := RingEquiv.ofBijective g ⟨hg, onto_of_integral R K D⟩
  let s := iso.symm.toRingHom.comp (Ideal.Quotient.mk Q)
  have hsa (x : P) : s (algebraMap P C x) = a x := by
    change iso.symm (f x) = a x
    exact iso.symm_apply_eq.mpr (hga x).symm
  refine ⟨s, RingHom.ext hsa, RingHom.ext fun c => ?_⟩
  obtain ⟨x, hx⟩ := ha (s c)
  have hc : f x = Ideal.Quotient.mk Q c := (hga x).symm.trans <| by
    rw [hx]
    exact iso.apply_symm_apply _
  have he : algebraMap P C x - c ∈ Q := Ideal.Quotient.eq.mp hc
  have hb0 : b (algebraMap P C x - c) = 0 := hQ he
  have hb : b (algebraMap P C x) = b c := sub_eq_zero.mp ((map_sub b _ _).symm.trans hb0)
  change v (s c) = b c
  rw [← hx]
  exact (DFunLike.congr_fun h x).symm.trans hb

private theorem quasiFinite_lift (R K P B : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [IsLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K]
    [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [CommRing B] [IsDomain B]
    [Algebra P B] [FaithfulSMul P B] [Algebra.FiniteType P B]
    (a : P →+* R) (ha : Function.Surjective a) (b : B →+* IsLocalRing.ResidueField R)
    (h : b.comp (algebraMap P B) = (IsLocalRing.residue R).comp a)
    [(RingHom.ker b).IsPrime] [Algebra.WeaklyQuasiFiniteAt P (RingHom.ker b)] :
    ∃ s : B →+* R, s.comp (algebraMap P B) = a ∧ (IsLocalRing.residue R).comp s = b := by
  let C := integralClosure P B
  let v := IsLocalRing.residue R
  obtain ⟨r, hr, hbij⟩ := Algebra.ZariskisMainProperty.of_finiteType_of_weaklyQuasiFiniteAt
    (R := P) (RingHom.ker b)
  let bc := b.comp (integralClosure P B).val.toRingHom
  obtain ⟨s₀, hs₀, hv₀⟩ := integral_lift R K P C _ v a ha bc h
  have hr' : b r.val ≠ 0 := hr
  have hu : IsUnit (s₀ r) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp <| by
    change v (s₀ r) ≠ 0
    exact (DFunLike.congr_fun hv₀ r).symm ▸ hr'
  let e := RingEquiv.ofBijective _ hbij
  let F : Localization.Away r →+* R := IsLocalization.Away.lift r hu
  let s := (F.comp e.symm.toRingHom).comp (algebraMap B (Localization.Away r.val))
  have hsC (c : C) : s (c : B) = s₀ c := by
    have he : e (algebraMap C (Localization.Away r) c) =
        algebraMap B (Localization.Away r.val) (c : B) := by
      change (Localization.awayMap (integralClosure P B).val.toRingHom r)
        (algebraMap (integralClosure P B) (Localization.Away r) c) = _
      simp only [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
      rfl
    change F (e.symm (algebraMap B (Localization.Away r.val) (c : B))) = s₀ c
    rw [← he, e.symm_apply_apply]
    exact IsLocalization.Away.lift_eq _ _ _
  refine ⟨s, RingHom.ext (fun x => (hsC (algebraMap P C x)).trans (DFunLike.congr_fun hs₀ x)),
    RingHom.ext fun x => ?_⟩
  obtain ⟨c, m, hc⟩ := Localization.awayMap_surjective_iff.mp hbij.2 x
  have hc' (c : C) : v (s (c : B)) = b (c : B) :=
    (congrArg v (hsC c)).trans (DFunLike.congr_fun hv₀ c)
  have H := hc' c
  change (c : B) = (r : B) ^ m * x at hc
  simp only [hc, map_mul, map_pow, hc' r] at H
  exact mul_left_cancel₀ (pow_ne_zero m hr') H

private theorem exists_coeff_dvd_all {R ι : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → R) : ∃ i ∈ s, ∀ j ∈ s, f i ∣ f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert a s ha ih =>
    by_cases h : s.Nonempty
    · obtain ⟨i, hi, hd⟩ := ih h
      rcases ValuationRing.dvd_total (f a) (f i) with h' | h'
      · exact ⟨a, Finset.mem_insert_self .., fun j hj => (Finset.mem_insert.mp hj).elim
          (fun e => e ▸ dvd_refl _) (fun hmem => h'.trans (hd j hmem))⟩
      · exact ⟨i, Finset.mem_insert_of_mem hi, fun j hj => (Finset.mem_insert.mp hj).elim
          (fun e => e ▸ h') (hd j)⟩
    · simp_all

private theorem injective_of_injective_reduction {R B D : Type*}
    [CommRing R] [IsDomain R] [ValuationRing R]
    [CommRing B] [IsDomain B] [Algebra R B] [FaithfulSMul R B] [CommRing D]
    {n : ℕ} (g : MvPolynomial (Fin n) R →ₐ[R] B) (π : B →+* D)
    (u : MvPolynomial (Fin n) (ResidueField R) →+* D) (hu : Function.Injective u)
    (hcomm : π.comp g.toRingHom = u.comp (MvPolynomial.map (residue R))) :
    Function.Injective g := by
  classical
  apply (injective_iff_map_eq_zero _).2
  intro f hf
  by_contra hne
  obtain ⟨i, hi, hd⟩ :=
    exists_coeff_dvd_all f.support (MvPolynomial.support_nonempty.mpr hne) f.coeff
  let a := f.coeff i
  have ha : a ≠ 0 := MvPolynomial.mem_support_iff.mp hi
  obtain ⟨q, he⟩ := (MvPolynomial.C_dvd_iff_dvd_coeff a f).2 fun j => by
    by_cases hj : j ∈ f.support
    · exact hd j hj
    · have h0 : f.coeff j = 0 := by simpa [MvPolynomial.mem_support_iff] using hj
      simp [h0]
  have hc : q.coeff i = 1 := by
    have he' : a = a * q.coeff i := by
      simpa only [MvPolynomial.coeff_C_mul] using
        congrArg (fun g : MvPolynomial (Fin n) R => g.coeff i) he
    exact mul_left_cancel₀ ha ((mul_one a).trans he').symm
  have hq : g q = 0 := by
    rw [he, map_mul, MvPolynomial.C_eq_algebraMap, g.commutes] at hf
    exact (mul_eq_zero.mp hf).resolve_left fun e =>
      ha ((FaithfulSMul.algebraMap_injective R B) (e.trans (map_zero _).symm))
  have hm : MvPolynomial.map (residue R) q = 0 := hu <| by
    simpa [hq] using (DFunLike.congr_fun hcomm q).symm
  have hcoeff := congrArg (fun q : MvPolynomial (Fin n) (ResidueField R) => q.coeff i) hm
  simp [MvPolynomial.coeff_map, hc] at hcoeff

private theorem isIntegrallyClosed_mvPolynomial_fin (R : Type*)
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (n : ℕ) :
    IsIntegrallyClosed (MvPolynomial (Fin n) R) := by
  induction n with
  | zero =>
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm.toRingEquiv
  | succ n ih =>
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv R n).symm.toRingEquiv

private theorem exists_lift_of_domain (R K B : Type*) [CommRing R] [IsDomain R] [ValuationRing R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K]
    [CommRing B] [IsDomain B] [Algebra R B] [FaithfulSMul R B] [Algebra.FiniteType R B]
    (b : B →ₐ[R] ResidueField R) : ∃ s : B →ₐ[R] R, ∀ x, residue R (s x) = b x := by
  classical
  let k := ResidueField R
  let J := (maximalIdeal R).map (algebraMap R B)
  let D := B ⧸ J
  have hJ : J ≤ RingHom.ker b.toRingHom := by
    refine Ideal.map_le_iff_le_comap.mpr fun r hr => ?_
    change b (algebraMap R B r) = 0
    simpa [b.commutes] using (residue_eq_zero_iff r).mpr hr
  let β := Ideal.Quotient.lift J b.toRingHom (fun _ hx => hJ hx)
  have : Nontrivial D := β.domain_nontrivial
  let kToD : k →+* D := Ideal.Quotient.lift (maximalIdeal R) (algebraMap R D)
    fun _ hr => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr)
  let : Algebra k D := kToD.toAlgebra
  have : IsScalarTower R k D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType k D := Algebra.FiniteType.of_restrictScalars_finiteType R k D
  -- Lift a Noether normalization of the special fibre one parameter at a time.
  obtain ⟨d, u, hu, hf⟩ := exists_finite_inj_algHom_of_fg k D
  let P := MvPolynomial (Fin d) R
  have : IsIntegrallyClosed P := isIntegrallyClosed_mvPolynomial_fin R d
  choose y hy using fun i : Fin d => Ideal.Quotient.mk_surjective (u (X i))
  let g : P →ₐ[R] B := MvPolynomial.aeval y
  let π := Ideal.Quotient.mk J
  let ρ : P →+* MvPolynomial (Fin d) k := MvPolynomial.map (residue R)
  have hπ : π.comp g.toRingHom = u.toRingHom.comp ρ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change π (g (C c)) = u (MvPolynomial.map (residue R) (C c))
      rw [MvPolynomial.map_C]
      exact (congrArg π (g.commutes c)).trans (u.commutes (residue R c)).symm
    · intro i
      change π (MvPolynomial.aeval y (X i)) = u (MvPolynomial.map (residue R) (X i))
      rw [MvPolynomial.aeval_X, MvPolynomial.map_X]
      exact hy i
  have hg := injective_of_injective_reduction g π u.toRingHom hu hπ
  let : Algebra P B := g.toRingHom.toAlgebra
  have : IsScalarTower R P B := IsScalarTower.of_algebraMap_eq fun r => (g.commutes r).symm
  have : FaithfulSMul P B := (faithfulSMul_iff_algebraMap_injective P B).2 hg
  have : Algebra.FiniteType P B := Algebra.FiniteType.of_restrictScalars_finiteType R P B
  have hFD : (algebraMap P D).Finite := by
    change (π.comp g.toRingHom).Finite
    rw [hπ]
    exact RingHom.Finite.comp hf (RingHom.Finite.of_surjective ρ
      (MvPolynomial.map_surjective _ residue_surjective))
  -- The fibre at the given parameters is a quotient of the finite special-fibre algebra.
  let Q := RingHom.ker b.toRingHom
  have : Q.IsPrime := RingHom.ker_isPrime b
  let H := (Q.under P).map (algebraMap P B)
  have hJH : J ≤ H := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply R P B]
    apply Ideal.mem_map_of_mem
    change b (algebraMap P B (algebraMap R P r)) = 0
    rw [← IsScalarTower.algebraMap_apply R P B]
    exact hJ (Ideal.mem_map_of_mem _ hr)
  have hFH : (algebraMap P (B ⧸ H)).Finite :=
    (RingHom.Finite.of_surjective (Ideal.Quotient.factor hJH)
      (Ideal.Quotient.factor_surjective hJH)).comp hFD
  have : Module.Finite P (B ⧸ H) := RingHom.finite_algebraMap.mp hFH
  have : Algebra.WeaklyQuasiFiniteAt P Q := by
    unfold Algebra.WeaklyQuasiFiniteAt Algebra.QuasiFiniteAt
    change Algebra.QuasiFinite P (Localization.AtPrime (Q.map (Ideal.Quotient.mk H)))
    infer_instance
  choose z hz using fun i : Fin d => (residue_surjective (R := R)) (b (y i))
  let a : P →ₐ[R] R := MvPolynomial.aeval z
  have ha : Function.Surjective a := fun r => ⟨C r, a.commutes r⟩
  have hba : b.toRingHom.comp (algebraMap P B) = (residue R).comp a.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change b (g (C c)) = residue R (a (C c))
      exact (congrArg b (g.commutes c)).trans <| (b.commutes c).trans
        (congrArg (residue R) (a.commutes c)).symm
    · intro i
      change b (MvPolynomial.aeval y (X i)) = residue R (MvPolynomial.aeval z (X i))
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      exact (hz i).symm
  obtain ⟨s, hs, hv⟩ := quasiFinite_lift R K P B a.toRingHom ha b.toRingHom hba
  refine ⟨⟨s, fun r => ?_⟩, fun x => DFunLike.congr_fun hv x⟩
  change s (algebraMap R B r) = r
  rw [IsScalarTower.algebraMap_apply R P B]
  exact (DFunLike.congr_fun hs (C r)).trans (a.commutes r)

/-- Every residue-field point of a flat finite-type algebra over a valuation ring with
algebraically closed fraction field lifts to a point over the valuation ring. More precisely,
for any `R`-algebra map `b : B →ₐ[R] ResidueField R`, there exists `s : B →ₐ[R] R` whose
composition with the residue map is `b`.

Sources: W. Gubler, *A guide to tropicalizations*, Proposition 4.14 (the rank-one case);
Stacks Project, §37.52, “Closed points in fibres”, Lemma 37.52.4. The affine algebraic
form for arbitrary valuation rings is proved here. -/
public theorem exists_algHom_lift_residue_of_flat_of_finiteType (R K B : Type*)
    [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K]
    [CommRing B] [Algebra R B] [Module.Flat R B] [Algebra.FiniteType R B]
    (b : B →ₐ[R] ResidueField R) : ∃ s : B →ₐ[R] R, ∀ x, residue R (s x) = b x := by
  have : IsIntegrallyClosed R := (ValuationRing.integers R K).isIntegrallyClosed
  let J := RingHom.ker b.toRingHom
  have : J.IsPrime := RingHom.ker_isPrime b
  obtain ⟨Q, hQ, hprime, hover⟩ := J.exists_ideal_le_liesOver_of_le
    (p := (⊥ : Ideal R)) (q := J.under R) bot_le
  let b' := Ideal.Quotient.liftₐ Q b (fun _ hx => hQ hx)
  have : FaithfulSMul R (B ⧸ Q) := (faithfulSMul_iff_algebraMap_injective R _).2 <| by
    apply (injective_iff_map_eq_zero _).2
    intro r hr
    have hr' : algebraMap R B r ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp hr
    exact (Q.mem_of_liesOver (⊥ : Ideal R) r).2 hr'
  obtain ⟨s, hs⟩ := exists_lift_of_domain R K (B ⧸ Q) b'
  exact ⟨s.comp (Ideal.Quotient.mkₐ R Q), fun x => hs (Ideal.Quotient.mk Q x)⟩

end ValuationRing
