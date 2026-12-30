/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.RingTheory.Valuation.ValuationSubring

import MathlibExt.RingTheory.Ideal.IntegralKrullDim
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic

/-!
# Noetherian domains of Krull dimension at most one

Facts about a Noetherian domain `A` of Krull dimension at most one, its fraction field `K` and its
localizations at primes, seen as subrings of `K`. The domain need not be integrally closed.

## Main results

* `KrullDimensionOne.exists_maximalIdeal_pow_le_span_singleton`: if `A` is local, a power of its
  maximal ideal lies in any given nonzero principal ideal.
* `KrullDimensionOne.exists_forall_inv_pow_mem`: if `A` is local and no valuation ring of `K`
  dominating `A` contains `t`, then all large powers of `t⁻¹` lie in `A`.
* `KrullDimensionOne.exists_forall_sub_mem_ofField`: elements of `K` prescribed at the primes of
  `A`, integral at all but finitely many of them, are approximated by one element of `K` up to
  elements integral at each prime.
* `KrullDimensionOne.finite_quotient_range_mulLeft`: for `A` of finite type over a field `k`, the
  quotient of a localization at a prime by a nonzero element is finite-dimensional over `k`.
* `KrullDimensionOne.exists_injective_isIntegral_polynomial`: if `A` is of finite type over a field
  `k` and not a field, then it is integral over an injective image of `k[X]`.
-/

public section

open IsLocalRing Polynomial

namespace KrullDimensionOne

variable {K : Type*} [Field K]

/-- In a Noetherian local domain of Krull dimension at most one, a power of the maximal ideal lies
in any given nonzero principal ideal. -/
theorem exists_maximalIdeal_pow_le_span_singleton {R : Type*} [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R] {b : R} (hb : b ≠ 0) :
    ∃ n, maximalIdeal R ^ n ≤ Ideal.span {b} := by
  have h := (isFiniteLength_iff_isNoetherian_isArtinian.mp
    (isFiniteLength_quotient_span_singleton R (mem_nonZeroDivisors_of_ne_zero hb))).2
  have : IsArtinianRing (R ⧸ Ideal.span {b}) := isArtinian_of_tower R h
  exact exists_maximalIdeal_pow_le_of_isArtinianRing_quotient _

/-- Let `R` be a subring of a field `K` with fraction field `K` that is a Noetherian local ring of
Krull dimension at most one, and let `t` be a nonzero element of `K` that lies in no valuation ring
of `K` dominating `R`. Then `t⁻¹ ^ l` lies in `R` for all large `l`. -/
theorem exists_forall_inv_pow_mem (R : Subring K) [IsLocalRing R] [IsNoetherianRing R]
    [Ring.KrullDimLE 1 R] [IsFractionRing R K] {t : K} (ht0 : t ≠ 0)
    (ht : ∀ V : ValuationSubring K, R ≤ V.toSubring →
      (∀ r ∈ maximalIdeal R, (r : K) ∈ V.nonunits) → t ∉ V) :
    ∃ M : ℕ, ∀ l ≥ M, t⁻¹ ^ l ∈ R := by
  let A := Algebra.adjoin R {t}
  let t' : A := ⟨t, Algebra.self_mem_adjoin_singleton R t⟩
  have hI : (maximalIdeal R).map (algebraMap R A) = ⊤ := by
    by_contra h
    obtain ⟨V, hV, hV'⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A.toSubring) _ h
    exact ht V (fun r hr ↦ hV (A.algebraMap_mem ⟨r, hr⟩))
      (fun r hr ↦ hV' ⟨_, Ideal.mem_map_of_mem _ hr, rfl⟩)
      (hV (Algebra.self_mem_adjoin_singleton R t))
  -- a polynomial with coefficients in the maximal ideal whose value at `t` is one
  obtain ⟨P, hP, hP1⟩ : ∃ P ∈ (maximalIdeal R).map (C : R →+* R[X]), aeval t P = 1 := by
    have hsurj : Function.Surjective (aeval t' : R[X] →ₐ[R] A) := by
      rintro ⟨a, ha⟩
      have ha' : a ∈ Algebra.adjoin R {t} := ha
      rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
      obtain ⟨p, hp⟩ := ha'
      exact ⟨p, Subtype.ext ((aeval_algHom_apply A.val t' p).symm.trans hp)⟩
    have h1 : (1 : A) ∈ ((maximalIdeal R).map (C : R →+* R[X])).map
        (aeval t' : R[X] →ₐ[R] A).toRingHom := by
      rw [Ideal.map_map, show (aeval t' : R[X] →ₐ[R] A).toRingHom.comp C = algebraMap R A from
        RingHom.ext fun r ↦ aeval_C t' r, hI]
      exact Submodule.mem_top
    obtain ⟨P, hP, hP1⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp h1
    refine ⟨P, hP, (aeval_algHom_apply A.val t' P).trans ?_⟩
    rw [← map_one A.val]
    exact congrArg A.val hP1
  rw [Ideal.mem_map_C_iff] at hP
  set s := t⁻¹ with hs
  set d := P.natDegree with hd
  let Q := P.reflect d
  have hQ : Q ∈ (maximalIdeal R).map (C : R →+* R[X]) := by
    rw [Ideal.mem_map_C_iff]
    intro n
    rw [coeff_reflect]
    exact hP _
  -- the relation for `t` becomes a relation of integral dependence for `s`
  have hsQ : s ^ d = aeval s Q := by
    let := invertibleOfNonzero ht0
    have h := eval₂_reflect_mul_pow (algebraMap R K) t d P le_rfl
    rw [invOf_eq_inv, ← aeval_def, ← aeval_def, hP1] at h
    rw [hs, inv_pow]
    exact (eq_inv_of_mul_eq_one_left h).symm
  have hu : IsUnit (1 - P.coeff 0) := by
    by_contra h
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr
      (by simpa using add_mem (show 1 - P.coeff 0 ∈ maximalIdeal R from h) (hP 0)))
  have hint : IsIntegral R s := by
    refine ⟨C (↑hu.unit⁻¹ : R) * (X ^ d - Q), ?_, ?_⟩
    · refine monic_of_natDegree_le_of_coeff_eq_one d ?_ ?_
      · refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
        · exact natDegree_X_pow_le d
        · exact natDegree_reflect_le.trans (by simp [hd])
      · rw [coeff_C_mul, coeff_sub, coeff_X_pow_self, coeff_reflect, revAt_le le_rfl, Nat.sub_self]
        exact hu.val_inv_mul
    · rw [← aeval_def, map_mul, map_sub, map_pow, aeval_X, hsQ, sub_self, mul_zero]
  -- a common denominator of `R[s]` absorbs a power of the maximal ideal
  let B := Algebra.adjoin R {s}
  let s' : B := ⟨s, Algebra.self_mem_adjoin_singleton R s⟩
  obtain ⟨a, ha, haB⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors R)
    hint.fg_adjoin_singleton
  obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_le_span_singleton (nonZeroDivisors.ne_zero ha)
  have hs'Q : s' ^ d ∈ (maximalIdeal R).map (algebraMap R B) := by
    have h1 : s' ^ d = aeval s' Q := Subtype.ext (hsQ.trans (aeval_algHom_apply B.val s' Q))
    have h2 := Ideal.mem_map_of_mem (aeval s' : R[X] →ₐ[R] B).toRingHom hQ
    rw [Ideal.map_map, show (aeval s' : R[X] →ₐ[R] B).toRingHom.comp C = algebraMap R B from
        RingHom.ext fun r ↦ aeval_C s' r] at h2
    rw [h1]
    exact h2
  have h3 : (s' ^ d) ^ n ∈ Ideal.span {algebraMap R B a} := by
    rw [← Set.image_singleton (f := algebraMap R B), ← Ideal.map_span]
    refine Ideal.map_mono hn ?_
    rw [Ideal.map_pow]
    exact Ideal.pow_mem_pow hs'Q n
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp h3
  refine ⟨d * n, fun l hl ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨r, hr⟩ := haB _ (b * s' ^ m).2
  have h4 : s ^ (d * n + m) = a • ((b * s' ^ m : B) : K) := by
    have h5 : s' ^ (d * n + m) = algebraMap R B a * (b * s' ^ m) := by
      rw [pow_add, pow_mul, hb, mul_assoc]
    rw [Algebra.smul_def]
    exact congrArg B.val h5
  rw [h4, ← hr]
  exact r.2

section Approximation

variable {A : Type*} [CommRing A] [IsDomain A] [Algebra A K] [IsFractionRing A K]

omit [IsDomain A] in
private theorem algebraMap_ne_zero_of_notMem {p : Ideal A} {b : A} (hb : b ∉ p) :
    algebraMap A K b ≠ 0 := by
  rw [Ne, IsFractionRing.to_map_eq_zero_iff]
  rintro rfl
  exact hb (zero_mem _)

/-- An element `g` of the fraction field of a domain `A` lies in the localization of `A` at a prime
`p` exactly when `g * b = a` for some `a` in `A` and some `b` in `A` outside `p`. -/
theorem mem_ofField_iff {p : Ideal A} [p.IsPrime] {g : K} :
    g ∈ Localization.subalgebra.ofField K p.primeCompl p.primeCompl_le_nonZeroDivisors ↔
      ∃ a b : A, b ∉ p ∧ g * algebraMap A K b = algebraMap A K a := by
  have h : g ∈ Localization.subalgebra.ofField K p.primeCompl p.primeCompl_le_nonZeroDivisors ↔
      ∃ (a s : A) (_ : s ∈ p.primeCompl), g = algebraMap A K a * (algebraMap A K s)⁻¹ := Iff.rfl
  rw [h]
  refine exists_congr fun a ↦ exists_congr fun b ↦ ?_
  rw [exists_prop]
  exact and_congr_right fun hb ↦ eq_mul_inv_iff_mul_eq₀ (algebraMap_ne_zero_of_notMem hb)

private theorem div_mem_ofField {p : Ideal A} [p.IsPrime] (a : A) {b : A} (hb : b ∉ p) :
    algebraMap A K a / algebraMap A K b ∈
      Localization.subalgebra.ofField K p.primeCompl p.primeCompl_le_nonZeroDivisors :=
  mem_ofField_iff.mpr ⟨a, b, hb, div_mul_cancel₀ _ (algebraMap_ne_zero_of_notMem hb)⟩

variable [IsNoetherianRing A] [Ring.KrullDimLE 1 A]

omit [IsDomain A] [IsNoetherianRing A] in
private theorem krullDimLE_one_localization (p : Ideal A) [p.IsPrime] :
    Ring.KrullDimLE 1 (Localization.AtPrime p) := by
  rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height p]
  exact (Ideal.height_le_ringKrullDim_of_ne_top ‹p.IsPrime›.ne_top).trans
    (Ring.krullDimLE_iff.mp inferInstance)

private theorem finite_setOf_mem {c : A} (hc : c ≠ 0) :
    {p : PrimeSpectrum A | c ∈ p.asIdeal}.Finite := by
  refine Set.Finite.of_finite_image (f := PrimeSpectrum.asIdeal)
    ((Ideal.span {c}).finite_minimalPrimes_of_isNoetherianRing.subset ?_)
    (fun x _ y _ h ↦ PrimeSpectrum.ext h)
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le
    ((Ideal.span_singleton_le_iff_mem p.asIdeal).mpr hp)
  have hq0 : q ≠ ⊥ := by
    rintro rfl
    exact hc (by simpa using hq.1.2 (Ideal.mem_span_singleton_self c))
  have := hq.1.1
  have := Ideal.isMaximal_of_isPrime_of_ne_bot q hq0
  rwa [← this.eq_of_le p.isPrime.ne_top hqp]

private theorem exists_pow_mul_mem {c : A} (hc : c ≠ 0) (p : Ideal A) [p.IsPrime] :
    ∃ n : ℕ, ∀ r ∈ p ^ n, ∃ a b : A, b ∉ p ∧ r * b = c * a := by
  have := krullDimLE_one_localization p
  have hc' : algebraMap A (Localization.AtPrime p) c ≠ 0 := by simpa using hc
  obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_le_span_singleton hc'
  refine ⟨n, fun r hr ↦ ?_⟩
  have h1 : algebraMap A (Localization.AtPrime p) r ∈ Ideal.span {algebraMap A _ c} := by
    refine hn ?_
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hr
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp h1
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl z
  refine ⟨a, b, b.2, ?_⟩
  apply IsLocalization.injective (Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors
  rw [map_mul, map_mul, hz, mul_assoc, IsLocalization.mk'_spec]

/-- Let `A` be a Noetherian domain of Krull dimension at most one with fraction field `K`, and let
`α p` be an element of `K` for each prime `p` of `A` that lies in the localization `A_p` for all but
finitely many `p`. Then there is a single `g` in `K` with `α p - g ∈ A_p` for every `p`. -/
theorem exists_forall_sub_mem_ofField (α : PrimeSpectrum A → K)
    (h : {p : PrimeSpectrum A | α p ∉ Localization.subalgebra.ofField K p.asIdeal.primeCompl
      p.asIdeal.primeCompl_le_nonZeroDivisors}.Finite) :
    ∃ g : K, ∀ p : PrimeSpectrum A, α p - g ∈ Localization.subalgebra.ofField K
      p.asIdeal.primeCompl p.asIdeal.primeCompl_le_nonZeroDivisors := by
  classical
  have hden : ∀ p, ∃ a b : A, b ≠ 0 ∧ α p = algebraMap A K a / algebraMap A K b := fun p ↦ by
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := A) (α p)
    exact ⟨a, b, nonZeroDivisors.ne_zero hb, hab.symm⟩
  choose a b hb hab using hden
  -- a common denominator of the finitely many elements that are not integral
  set c := ∏ p ∈ h.toFinset, b p with hc
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ ↦ hb p
  have hcK : algebraMap A K c ≠ 0 := by rwa [Ne, IsFractionRing.to_map_eq_zero_iff]
  have hbp : ∀ p ∈ h.toFinset, b p ∈ p.asIdeal := by
    intro p hp
    by_contra hbp
    rw [Set.Finite.mem_toFinset] at hp
    exact hp (by rw [hab p]; exact div_mem_ofField _ hbp)
  let e : PrimeSpectrum A → A := fun p ↦
    if p ∈ h.toFinset then a p * ∏ p' ∈ h.toFinset.erase p, b p' else 0
  have he : ∀ p ∈ h.toFinset, α p = algebraMap A K (e p) / algebraMap A K c := by
    intro p hp
    have h1 : algebraMap A K (∏ p' ∈ h.toFinset.erase p, b p') ≠ 0 := by
      rw [Ne, IsFractionRing.to_map_eq_zero_iff]
      exact Finset.prod_ne_zero_iff.mpr fun p' _ ↦ hb p'
    simp only [e, hp, ite_true]
    rw [hab p, hc, ← Finset.mul_prod_erase _ _ hp, map_mul, map_mul, mul_div_mul_right _ _ h1]
  -- the Chinese remainder theorem at the primes containing the denominator
  let J := {p : PrimeSpectrum A | c ∈ p.asIdeal}
  have : Finite J := finite_setOf_mem hc0
  choose n hn using fun p : J ↦ exists_pow_mul_mem hc0 p.1.asIdeal
  have hmax : ∀ p : J, p.1.asIdeal.IsMaximal := fun p ↦
    Ideal.isMaximal_of_isPrime_of_ne_bot _ (by
      intro h0
      have := p.2
      simp only [J, Set.mem_ofPred_eq, h0, Ideal.mem_bot] at this
      exact hc0 this)
  have hcop : Pairwise (Function.onFun IsCoprime fun p : J ↦ p.1.asIdeal ^ n p) := by
    intro p q hpq
    have : p.1.asIdeal ≠ q.1.asIdeal := fun h ↦ hpq (Subtype.ext (PrimeSpectrum.ext h))
    exact (Ideal.isCoprime_of_isMaximal this).pow
  obtain ⟨r, hr⟩ := Ideal.exists_forall_sub_mem_ideal hcop fun p ↦ e p
  refine ⟨algebraMap A K r / algebraMap A K c, fun p ↦ ?_⟩
  by_cases hcp : c ∈ p.asIdeal
  · obtain ⟨a', b', hb', h1⟩ := hn ⟨p, hcp⟩ _ (hr ⟨p, hcp⟩)
    have h2 : algebraMap A K r / algebraMap A K c - algebraMap A K (e p) / algebraMap A K c =
        algebraMap A K a' / algebraMap A K b' := by
      have h3 := congrArg (algebraMap A K) h1
      simp only [map_mul, map_sub] at h3
      rw [← sub_div, div_eq_div_iff hcK (algebraMap_ne_zero_of_notMem hb'), h3, mul_comm]
    by_cases hp : p ∈ h.toFinset
    · rw [he p hp, ← neg_sub, h2]
      exact neg_mem (div_mem_ofField _ hb')
    · have h4 : e p = 0 := by simp only [e, hp, ite_false]
      rw [h4, map_zero, zero_div, sub_zero] at h2
      rw [h2]
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hp
      exact sub_mem hp (div_mem_ofField _ hb')
  · have hp : p ∉ h.toFinset := fun hp ↦ hcp (by
      rw [hc, ← Finset.mul_prod_erase _ _ hp]
      exact Ideal.mul_mem_right _ _ (hbp p hp))
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hp
    exact sub_mem hp (div_mem_ofField _ hcp)

end Approximation

section FiniteType

variable {k A : Type*} [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
  [Ring.KrullDimLE 1 A]

private theorem isArtinian_quotient_span [IsNoetherianRing A] {c : A} (hc : c ≠ 0) :
    IsArtinian A (A ⧸ Ideal.span {c}) :=
  (isFiniteLength_iff_isNoetherian_isArtinian.mp
    (isFiniteLength_quotient_span_singleton A (mem_nonZeroDivisors_of_ne_zero hc))).2

/-- Let `A` be a domain of finite type over a field `k` of Krull dimension at most one, with
fraction field `K`, and let `O` be the localization of `A` at a prime `p`, as a `k`-subalgebra of
`K`. Then the quotient of `O` by the multiples of a nonzero element is finite-dimensional over
`k`. -/
theorem finite_quotient_range_mulLeft [Algebra A K] [IsFractionRing A K] [Algebra k K]
    [IsScalarTower k A K] (p : Ideal A) [p.IsPrime] (O : Subalgebra k K)
    (hO : ∀ g, g ∈ O ↔
      g ∈ Localization.subalgebra.ofField K p.primeCompl p.primeCompl_le_nonZeroDivisors)
    (b : O) (hb : b ≠ 0) : Module.Finite k (O ⧸ LinearMap.range (LinearMap.mulLeft k b)) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨c, s, hs, hcs⟩ := mem_ofField_iff.mp ((hO b).mp b.2)
  have hne : ∀ u : A, u ∉ p → algebraMap A K u ≠ 0 := fun u hu ↦ algebraMap_ne_zero_of_notMem hu
  have hbK : (b : K) ≠ 0 := fun h ↦ hb (Subtype.ext h)
  have hc : c ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_eq_zero] at hcs
    exact hcs.elim hbK (hne s hs)
  have hart := isArtinian_quotient_span hc
  have hmem : ∀ a : A, algebraMap A K a ∈ O := fun a ↦ (hO _).mpr (Subalgebra.algebraMap_mem _ a)
  have hdiv : ∀ a u : A, u ∉ p → algebraMap A K a / algebraMap A K u ∈ O := fun a u hu ↦
    (hO _).mpr (div_mem_ofField a hu)
  let φ : A →ₗ[k] O := LinearMap.codRestrict (Subalgebra.toSubmodule O)
    (IsScalarTower.toAlgHom k A K).toLinearMap hmem
  let ψ : A →ₗ[k] (O ⧸ LinearMap.range (LinearMap.mulLeft k b)) := (Submodule.mkQ _) ∘ₗ φ
  have hker : (Ideal.span {c}).restrictScalars k ≤ LinearMap.ker ψ := by
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hx
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨_, hmem (s * a)⟩, Subtype.ext ?_⟩
    change (b : K) * algebraMap A K (s * a) = algebraMap A K (c * a)
    rw [map_mul, map_mul, ← hcs]
    ring
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨⟨g, hg⟩, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨a, u, hu, hau⟩ := mem_ofField_iff.mp ((hO g).mp hg)
    obtain ⟨n, y, hy⟩ := IsArtinian.exists_pow_succ_smul_dvd u (1 : A ⧸ Ideal.span {c})
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h1 : u ^ n * 1 - u ^ (n + 1) * y ∈ Ideal.span {c} := (Ideal.Quotient.eq).mp hy.symm
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp h1
    have hu' : u ^ (n + 1) ∉ p := fun h ↦ hu (‹p.IsPrime›.mem_of_pow_mem _ h)
    refine ⟨a * y, (Submodule.Quotient.eq _).mpr
      ⟨⟨_, hdiv (-(a * s * z)) (u ^ (n + 1)) hu'⟩, Subtype.ext ?_⟩⟩
    change (b : K) * (algebraMap A K (-(a * s * z)) / algebraMap A K (u ^ (n + 1))) =
      algebraMap A K (a * y) - g
    have hg' : g = algebraMap A K a / algebraMap A K u := by rw [eq_div_iff (hne u hu), hau]
    have hz' := congrArg (algebraMap A K) hz
    have hne' := hne u hu
    simp only [map_mul, map_sub, map_pow, map_neg, mul_one] at hz' ⊢
    rw [hg']
    field_simp
    rw [← hcs] at hz'
    linear_combination (algebraMap A K a * algebraMap A K u) * hz'
  have : IsArtinianRing (A ⧸ Ideal.span {c}) := isArtinian_of_tower A hart
  have : Module.Finite k (A ⧸ (Ideal.span {c}).restrictScalars k) :=
    Module.finite_of_isArtinianRing k (A ⧸ Ideal.span {c})
  refine Module.Finite.of_surjective (((Ideal.span {c}).restrictScalars k).liftQ ψ hker) fun y ↦ ?_
  obtain ⟨a, rfl⟩ := hsurj y
  exact ⟨Submodule.Quotient.mk a, rfl⟩

variable (k A) in
/-- A domain of finite type over a field `k`, of Krull dimension at most one and not a field, is
integral over an injective image of the polynomial ring `k[X]`. -/
theorem exists_injective_isIntegral_polynomial (hA : ¬ IsField A) :
    ∃ φ : k[X] →ₐ[k] A, Function.Injective φ ∧ φ.IsIntegral := by
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  have hdim : ringKrullDim A = s := by
    let : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
    have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨fun a ↦ hint a⟩
    rw [ringKrullDim_eq_of_integral_of_injective (A := MvPolynomial (Fin s) k) (B := A) hinj]
    simp [ringKrullDim_eq_zero_of_field]
  have h1 : s ≤ 1 := by
    have := Ring.krullDimLE_iff.mp ‹Ring.KrullDimLE 1 A›
    rw [hdim] at this
    exact_mod_cast this
  have h0 : s ≠ 0 := by
    rintro rfl
    have : Ring.KrullDimLE 0 A := by rw [Ring.krullDimLE_iff, hdim]
    exact hA Ring.KrullDimLE.isField_of_isDomain
  obtain rfl : s = 1 := by omega
  let e := (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm
  exact ⟨g.comp e.toAlgHom, hinj.comp e.injective,
    RingHom.IsIntegral.trans e.toAlgHom.toRingHom g.toRingHom
      (RingHom.isIntegral_of_surjective _ e.surjective) hint⟩

end FiniteType

end KrullDimensionOne
