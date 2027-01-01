/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
import MathlibExt.RingTheory.KrullDimTranscendenceDegree
import MathlibExt.RingTheory.Ideal.IntegralKrullDim
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-!
# The dimension formula for finitely generated domains over a field

In a finitely generated domain over a field, the height of a prime plus the dimension of the
quotient by it is the dimension of the ring (`Algebra.height_add_ringKrullDim_quotient`), and such
a domain is catenary in the form `Algebra.height_le_height_add_height_quotient`. For polynomial
rings this follows by induction on the number of variables, the polynomial extension being flat;
in general by Noether normalization, going down over the normal polynomial ring and
incomparability. It follows that every maximal chain of primes has length the dimension
(`Algebra.length_eq_ringKrullDim_of_isMaxChain`).

## References

* [A. Gathmann, *Commutative Algebra* (Lemma 11.6 and Corollary 11.12)][gathmann2014commutative]
  (not read; unverified).
* [A. Altman and S. Kleiman, *A Term of Commutative Algebra* (Lemma (15.9), p. 91, and Theorem
  (15.13), p. 92)][altman2013term] (not read; unverified).
* [D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry* (Chapter
  13)][eisenbud1995commutative] (not read; unverified).
-/

@[expose] public section

open Polynomial

namespace Algebra

universe u

/-- A finitely generated domain over a field has finite dimension. -/
theorem exists_ringKrullDim_eq_natCast {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [IsDomain A] : ∃ n : ℕ, ringKrullDim A = n := by
  rw [Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType K A]
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp
    (trdeg_lt_aleph0_of_finiteType : Algebra.trdeg K A < Cardinal.aleph0)
  exact ⟨n, by rw [hn, Cardinal.toENat_nat]; rfl⟩

/-- **Height plus coheight.** The height of a prime plus the dimension of the quotient by it is at
most the dimension of the ring. -/
private theorem height_add_ringKrullDim_quotient_le {A : Type u} [CommRing A] (q : Ideal A)
    [q.IsPrime] : (q.height : WithBot ℕ∞) + ringKrullDim (A ⧸ q) ≤ ringKrullDim A := by
  have : Nonempty (PrimeSpectrum A) := ⟨⟨q, inferInstance⟩⟩
  have h1 : q.height = Order.height (⟨q, inferInstance⟩ : PrimeSpectrum A) :=
    PrimeSpectrum.height_eq_orderHeight ⟨q, inferInstance⟩
  have h2 : ringKrullDim (A ⧸ q) =
      (Order.coheight (⟨q, inferInstance⟩ : PrimeSpectrum A) : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient, Order.coheight_eq_krullDim_Ici]
    rfl
  rw [h1, h2, ← WithBot.coe_add, ringKrullDim,
    Order.krullDim_eq_iSup_height_add_coheight_of_nonempty, WithBot.coe_le_coe]
  exact le_iSup (fun a : PrimeSpectrum A ↦ Order.height a + Order.coheight a) _

/-- The dimension of a finitely generated domain over a field does not decrease along an injective
map to another one, by transcendence degrees. -/
private theorem ringKrullDim_le_of_injective_algHom {K A B : Type u} [Field K] [CommRing A]
    [CommRing B] [Algebra K A] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    [IsDomain A] [IsDomain B] (g : A →ₐ[K] B) (hg : Function.Injective g) :
    ringKrullDim A ≤ ringKrullDim B := by
  rw [Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType K A,
    Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType K B, WithBot.coe_le_coe]
  exact Cardinal.toENat.monotone' (trdeg_le_of_injective g hg)

/-- **Dimension formula along a polynomial extension.** If a finitely generated domain `R` over a
field satisfies the dimension formula, so does `R[X]`: the extension is flat, so the height of a
prime `Q` is the height of its contraction `q` plus its height `h` in the quotient `R[X] ⧸ q R[X]`
by the extended ideal, a polynomial ring over `R ⧸ q`; the quotient `R[X] ⧸ Q` contains `R ⧸ q`, so
it has dimension at least that of `R ⧸ q`, while `h` plus its dimension is at most that of
`R[X] ⧸ q R[X]`, one more; and `h = 0` exactly when `Q = q R[X]`. -/
private theorem polynomial_height_add_ringKrullDim_quotient {K R : Type u} [Field K] [CommRing R]
    [IsDomain R] [Algebra K R] [Algebra.FiniteType K R]
    (hR : ∀ (q : Ideal R) [q.IsPrime],
      (q.height : WithBot ℕ∞) + ringKrullDim (R ⧸ q) = ringKrullDim R)
    (Q : Ideal R[X]) [Q.IsPrime] :
    (Q.height : WithBot ℕ∞) + ringKrullDim (R[X] ⧸ Q) = ringKrullDim R + 1 := by
  classical
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  have : Algebra.FiniteType K R[X] :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K R)
      (inferInstance : Algebra.FiniteType R R[X])
  set q' := Q.under R with hq'
  set I := q'.map (algebraMap R R[X]) with hI
  have : Q.LiesOver q' := ⟨rfl⟩
  have hht := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown q' Q
  have hIprime : I.IsPrime := (Ideal.isPrime_map_C_of_isPrime : (q'.map C).IsPrime)
  have hIQ : I ≤ Q := Ideal.map_le_iff_le_comap.mpr le_rfl
  have hker : RingHom.ker (Ideal.Quotient.mk I) ≤ Q := by rwa [Ideal.mk_ker]
  have hQbprime : (Q.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  -- the dimension of the quotient by the extended ideal
  have hdimT : ringKrullDim (R[X] ⧸ I) = ringKrullDim (R ⧸ q') + 1 := by
    have e := ringKrullDim_eq_of_ringEquiv (Ideal.polynomialQuotientEquivQuotientPolynomial q')
    rw [Polynomial.ringKrullDim_of_isNoetherianRing] at e
    exact e.symm
  -- the easy inequality in the quotient by the extended ideal
  have hED := height_add_ringKrullDim_quotient_le (Q.map (Ideal.Quotient.mk I))
  rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hIQ), hdimT] at hED
  -- the quotient below embeds
  have hemb : ringKrullDim (R ⧸ q') ≤ ringKrullDim (R[X] ⧸ Q) := by
    refine ringKrullDim_le_of_injective_algHom (K := K)
      (Ideal.quotientMapₐ Q (Polynomial.CAlgHom : R →ₐ[K] R[X]) le_rfl) ?_
    exact Ideal.quotientMap_injective' (H := le_rfl) le_rfl
  -- zero height modulo the extended ideal means the extended prime
  have hzero : (Q.map (Ideal.Quotient.mk I)).height = 0 →
      ringKrullDim (R[X] ⧸ Q) = ringKrullDim (R ⧸ q') + 1 := by
    intro h0
    have hbot := Ideal.height_eq_zero_iff_eq_bot.mp h0
    have h1 : (Q.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = Q := by
      rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left.mpr hker]
    rw [hbot, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at h1
    rw [← hdimT]
    exact (ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq h1)).symm
  -- everything is finite
  have := hR q'
  obtain ⟨r, hr⟩ := exists_ringKrullDim_eq_natCast (K := K) (A := R)
  obtain ⟨δ, hδ⟩ := exists_ringKrullDim_eq_natCast (K := K) (A := R ⧸ q')
  obtain ⟨d, hd⟩ := exists_ringKrullDim_eq_natCast (K := K) (A := R[X] ⧸ Q)
  obtain ⟨x, hx⟩ : ∃ x : ℕ, q'.height = x :=
    ⟨_, (ENat.natCast_toNat Ideal.height_ne_top_of_isPrime).symm⟩
  obtain ⟨y, hy⟩ : ∃ y : ℕ, Q.height = y :=
    ⟨_, (ENat.natCast_toNat Ideal.height_ne_top_of_isPrime).symm⟩
  obtain ⟨h, hh⟩ : ∃ h : ℕ, (Q.map (Ideal.Quotient.mk I)).height = h :=
    ⟨_, (ENat.natCast_toNat Ideal.height_ne_top_of_isPrime).symm⟩
  rw [hx, hδ, hr] at this
  rw [hy, hx, hh] at hht
  rw [hh, hd, hδ] at hED
  rw [hδ, hd] at hemb
  rw [hh, hd, hδ] at hzero
  have e1 : x + δ = r := by exact_mod_cast this
  have e2 : y = x + h := by exact_mod_cast hht
  have e3 : h + d ≤ δ + 1 := by exact_mod_cast hED
  have e4 : δ ≤ d := by exact_mod_cast hemb
  have e5 : h = 0 → d = δ + 1 := fun h0 ↦ by
    have := hzero (by rw [h0]; rfl)
    exact_mod_cast this
  rw [hy, hd, hr]
  have : y + d = r + 1 := by
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    · have := e5 h0
      omega
    · omega
  exact_mod_cast this

/-- **Dimension formula for polynomial rings.** In the polynomial ring in `n` variables over a
field, the height of a prime plus the dimension of the quotient by it is `n`, by induction on `n`
(`polynomial_height_add_ringKrullDim_quotient`). -/
private theorem mvPolynomial_height_add_ringKrullDim_quotient {K : Type u} [Field K] :
    ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin n) K)) [q.IsPrime],
      (q.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin n) K ⧸ q) = n
  | 0, q, _ => by
    have hdim : ringKrullDim (MvPolynomial (Fin 0) K) = 0 := by
      simp [ringKrullDim_eq_zero_of_field]
    have h := height_add_ringKrullDim_quotient_le q
    rw [hdim] at h
    have : Nontrivial (MvPolynomial (Fin 0) K ⧸ q) :=
      Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top inferInstance)
    have h0 : 0 ≤ ringKrullDim (MvPolynomial (Fin 0) K ⧸ q) := ringKrullDim_nonneg_of_nontrivial
    have h1 : (0 : WithBot ℕ∞) ≤ (q.height : WithBot ℕ∞) := WithBot.coe_le_coe.mpr zero_le
    push_cast
    exact le_antisymm h (add_nonneg h1 h0)
  | n + 1, q, _ => by
    let e := (MvPolynomial.finSuccEquiv K n).toRingEquiv
    have hQ : (q.map e).IsPrime := Ideal.map_isPrime_of_equiv e
    have h1 : (q.map e).height = q.height := RingEquiv.height_map e q
    have h2 : ringKrullDim (MvPolynomial (Fin (n + 1)) K ⧸ q) =
        ringKrullDim ((MvPolynomial (Fin n) K)[X] ⧸ q.map e) :=
      ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv q (q.map e) e rfl)
    have hdimn : ringKrullDim (MvPolynomial (Fin n) K) = n := by
      simp [ringKrullDim_eq_zero_of_field]
    have hstep := polynomial_height_add_ringKrullDim_quotient (K := K)
      (R := MvPolynomial (Fin n) K) (fun q' _ ↦ by
        rw [mvPolynomial_height_add_ringKrullDim_quotient n q', hdimn]) (q.map e)
    rw [h2, ← h1, hstep, hdimn]
    push_cast
    rfl

/-- In an integral extension, a prime has height zero modulo the extension of its contraction. -/
private theorem height_map_quotient_eq_zero {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] (q : Ideal S) [q.IsPrime] :
    (q.map (Ideal.Quotient.mk ((q.under R).map (algebraMap R S)))).height = 0 := by
  classical
  set I := (q.under R).map (algebraMap R S) with hI
  have hIq : I ≤ q := Ideal.map_le_iff_le_comap.mpr le_rfl
  have hker : RingHom.ker (Ideal.Quotient.mk I) ≤ q := by rwa [Ideal.mk_ker]
  have hprime : (q.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hcomap : (q.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = q := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left.mpr hker]
  rw [Ideal.height_eq_zero_iff]
  refine ⟨⟨hprime, bot_le⟩, fun J hJ hJq ↦ ?_⟩
  have := hJ.1
  set J' := J.comap (Ideal.Quotient.mk I) with hJ'
  have hJ'q : J' ≤ q := hcomap ▸ Ideal.comap_mono hJq
  have hIJ' : I ≤ J' := fun x hx ↦ by
    rw [hJ', Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact zero_mem _
  have hqJ' : q ≤ J' := by
    by_contra hnot
    obtain ⟨x, hxq, hxJ⟩ := Set.not_subset.mp hnot
    have hlt := Ideal.under_lt_under_of_integral_mem_sdiff (R := R) hJ'q ⟨hxq, hxJ⟩
      (Algebra.IsIntegral.isIntegral x)
    have hle : q.under R ≤ J'.under R := fun r hr ↦
      hIJ' (Ideal.mem_map_of_mem _ hr)
    exact lt_irrefl _ (lt_of_lt_of_le hlt hle)
  calc q.map (Ideal.Quotient.mk I) ≤ J'.map (Ideal.Quotient.mk I) := Ideal.map_mono hqJ'
    _ = J := Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective J

/-- **Dimension formula.** In a finitely generated domain over a field, the height of a prime plus
the dimension of the quotient by it is the dimension of the ring. By Noether normalization the
domain is integral over a polynomial ring `P`, with the same dimension; the quotient by a prime `q`
is integral over the quotient of `P` by its contraction, with the same dimension; and the height of
`q` is that of its contraction, by going down (`P` is normal) and incomparability
(`height_map_quotient_eq_zero`). This reduces the formula to polynomial rings
(`mvPolynomial_height_add_ringKrullDim_quotient`).

Source: [A. Gathmann, *Commutative Algebra* (Lemma 11.6 and Corollary
11.12)][gathmann2014commutative] (not read; unverified), for rings whose maximal chains of primes
have one common length and for finitely generated domains, and [D. Eisenbud, *Commutative Algebra
with a View Toward Algebraic Geometry* (Chapter 13)][eisenbud1995commutative] (not read;
unverified); formalized here. -/
theorem height_add_ringKrullDim_quotient {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [IsDomain A] (q : Ideal A) [q.IsPrime] :
    (q.height : WithBot ℕ∞) + ringKrullDim (A ⧸ q) = ringKrullDim A := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K A
  let : Algebra (MvPolynomial (Fin s) K) A := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) K) A := ⟨fun a ↦ hint a⟩
  have hinj' : Function.Injective (algebraMap (MvPolynomial (Fin s) K) A) := hinj
  have : FaithfulSMul (MvPolynomial (Fin s) K) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj'
  have hdimA : ringKrullDim A = s := by
    rw [ringKrullDim_eq_of_integral_of_injective hinj']
    simp [ringKrullDim_eq_zero_of_field]
  have hdimq : ringKrullDim (A ⧸ q) =
      ringKrullDim (MvPolynomial (Fin s) K ⧸ q.under (MvPolynomial (Fin s) K)) :=
    ringKrullDim_eq_of_integral_of_injective Ideal.algebraMap_quotient_injective
  have : q.LiesOver (q.under (MvPolynomial (Fin s) K)) := ⟨rfl⟩
  have hht := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (q.under (MvPolynomial (Fin s) K)) q
  rw [height_map_quotient_eq_zero q, add_zero] at hht
  rw [hdimA, hdimq, hht]
  exact mvPolynomial_height_add_ringKrullDim_quotient s _

/-- **Catenarity.** In a finitely generated domain over a field, the height of a prime `q`
containing a prime `p` is at most the height of `p` plus the height of `q ⧸ p` in `A ⧸ p`, by the
dimension formula (`height_add_ringKrullDim_quotient`) for `A` and for `A ⧸ p`.

Source: [A. Gathmann, *Commutative Algebra* (Corollary 11.12)][gathmann2014commutative] (not read;
unverified), for the common length of the maximal chains of primes, and [D. Eisenbud, *Commutative
Algebra with a View Toward Algebraic Geometry* (Chapter 13)][eisenbud1995commutative] (not read;
unverified); formalized here. -/
theorem height_le_height_add_height_quotient {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [IsDomain A] (p : Ideal A) [p.IsPrime] (Q : Ideal (A ⧸ p))
    [Q.IsPrime] : (Q.comap (Ideal.Quotient.mk p)).height ≤ p.height + Q.height := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  set q := Q.comap (Ideal.Quotient.mk p) with hq
  have hpq : p ≤ q := fun x hx ↦ by
    rw [hq, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact zero_mem _
  have hQ : Q = q.map (Ideal.Quotient.mk p) := (Ideal.map_comap_of_surjective _
    Ideal.Quotient.mk_surjective Q).symm
  have e : (A ⧸ p) ⧸ Q ≃+* A ⧸ q := by
    rw [hQ]
    exact DoubleQuot.quotQuotEquivQuotOfLE hpq
  have h1 := height_add_ringKrullDim_quotient (K := K) q
  have h2 := height_add_ringKrullDim_quotient (K := K) p
  have h3 := height_add_ringKrullDim_quotient (K := K) (A := A ⧸ p) Q
  rw [ringKrullDim_eq_of_ringEquiv e] at h3
  obtain ⟨a, ha⟩ := exists_ringKrullDim_eq_natCast (K := K) (A := A)
  obtain ⟨b, hb⟩ := exists_ringKrullDim_eq_natCast (K := K) (A := A ⧸ p)
  obtain ⟨c, hc⟩ := exists_ringKrullDim_eq_natCast (K := K) (A := A ⧸ q)
  obtain ⟨x, hx⟩ : ∃ x : ℕ, q.height = x :=
    ⟨_, (ENat.natCast_toNat Ideal.height_ne_top_of_isPrime).symm⟩
  obtain ⟨y, hy⟩ : ∃ y : ℕ, p.height = y :=
    ⟨_, (ENat.natCast_toNat Ideal.height_ne_top_of_isPrime).symm⟩
  have : IsNoetherianRing (A ⧸ p) := inferInstance
  obtain ⟨z, hz⟩ : ∃ z : ℕ, Q.height = z :=
    ⟨_, (ENat.natCast_toNat Ideal.height_ne_top_of_isPrime).symm⟩
  rw [ha, hc, hx] at h1
  rw [ha, hb, hy] at h2
  rw [hb, hc, hz] at h3
  have h1' : x + c = a := by exact_mod_cast h1
  have h2' : y + b = a := by exact_mod_cast h2
  have h3' : z + c = b := by exact_mod_cast h3
  rw [hx, hy, hz]
  exact_mod_cast (show x ≤ y + z by omega)

/-- **Maximal chains of primes have length the dimension.** In a finitely generated domain `A` over
a field, a chain of primes to which no prime can be added has length `dim A`. It starts at `0`, it
ends at a maximal ideal, and no prime lies strictly between two consecutive terms, so the height of
its `i`-th term is at most `i` by catenarity (`height_le_height_add_height_quotient`); the dimension
formula (`height_add_ringKrullDim_quotient`) at the last term bounds `dim A` by the length.

Source: [A. Gathmann, *Commutative Algebra* (Corollary 11.12)][gathmann2014commutative] (not read;
unverified) and [A. Altman and S. Kleiman, *A Term of Commutative Algebra* (Lemma (15.9), p. 91, and
Theorem (15.13), p. 92)][altman2013term] (not read; unverified); formalized here. -/
theorem length_eq_ringKrullDim_of_isMaxChain {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [IsDomain A] (c : LTSeries (PrimeSpectrum A))
    (hc : IsMaxChain (· ≤ ·) (Set.range c)) : (c.length : WithBot ℕ∞) = ringKrullDim A := by
  have hmem {x : PrimeSpectrum A} (hx : ∀ i, x ≤ c i ∨ c i ≤ x) : ∃ i, c i = x := by
    have hx' : x ∈ Set.range c := by
      rw [hc.2 (hc.1.insert fun z ⟨i, hi⟩ _ ↦ hi ▸ hx i) (Set.subset_insert _ _)]
      exact Set.mem_insert _ _
    exact hx'
  have hht (i : Fin (c.length + 1)) : (c i).asIdeal.height ≤ (i : ℕ) := by
    induction i using Fin.induction with
    | zero =>
      obtain ⟨j, hj⟩ := hmem fun i ↦ Or.inl (bot_le (a := c i))
      have h0 : c 0 = ⊥ := le_bot_iff.mp (hj ▸ c.monotone (Fin.zero_le j))
      rw [h0, PrimeSpectrum.asIdeal_bot, Ideal.height_bot]
      exact bot_le
    | succ i ih =>
      set p := (c i.castSucc).asIdeal
      set q := (c i.succ).asIdeal
      have hlt : c i.castSucc < c i.succ := c.strictMono i.castSucc_lt_succ
      have hker : RingHom.ker (Ideal.Quotient.mk p) ≤ q := by
        rw [Ideal.mk_ker]; exact hlt.le
      have : (q.map (Ideal.Quotient.mk p)).IsPrime :=
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
      have hcomap : (q.map (Ideal.Quotient.mk p)).comap (Ideal.Quotient.mk p) = q := by
        rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left.mpr hker]
      have h1 : (q.map (Ideal.Quotient.mk p)).height ≤ (1 : ℕ) := by
        rw [Ideal.height_le_iff]
        intro P hP hPlt
        have hpP : p ≤ P.comap (Ideal.Quotient.mk p) := fun x hx ↦ by
          rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
          exact zero_mem _
        have hPq : P.comap (Ideal.Quotient.mk p) < q := by
          refine lt_of_le_of_ne (hcomap ▸ Ideal.comap_mono hPlt.le) fun h ↦ hPlt.ne ?_
          rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective P, h]
        have hP' : (P.comap (Ideal.Quotient.mk p)).IsPrime := inferInstance
        have hxp : P.comap (Ideal.Quotient.mk p) = p := by
          by_contra hne
          have hlt₁ : c i.castSucc < ⟨P.comap (Ideal.Quotient.mk p), hP'⟩ :=
            lt_of_le_of_ne hpP fun h ↦ hne (congrArg PrimeSpectrum.asIdeal h).symm
          have hlt₂ : (⟨P.comap (Ideal.Quotient.mk p), hP'⟩ : PrimeSpectrum A) < c i.succ := hPq
          obtain ⟨j, hj⟩ := hmem (x := ⟨P.comap (Ideal.Quotient.mk p), hP'⟩) fun j ↦ by
            rcases le_or_gt j i.castSucc with hji | hij
            · exact Or.inr ((c.monotone hji).trans hlt₁.le)
            · exact Or.inl (hlt₂.le.trans (c.monotone (Fin.castSucc_lt_iff_succ_le.mp hij)))
          rw [← hj] at hlt₁ hlt₂
          exact absurd (Fin.castSucc_lt_iff_succ_le.mp (c.strictMono.lt_iff_lt.mp hlt₁))
            (not_le.mpr (c.strictMono.lt_iff_lt.mp hlt₂))
        rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective P, hxp,
          Ideal.map_quotient_self, Ideal.height_bot]
        exact zero_lt_one
      calc q.height = ((q.map (Ideal.Quotient.mk p)).comap (Ideal.Quotient.mk p)).height := by
            rw [hcomap]
        _ ≤ p.height + (q.map (Ideal.Quotient.mk p)).height :=
            height_le_height_add_height_quotient (K := K) p _
        _ ≤ _ := by
            rw [Fin.val_succ, Nat.cast_add]
            exact add_le_add ih h1
  have hmax : c.last.asIdeal.IsMaximal := by
    obtain ⟨m, hm, hle⟩ := c.last.asIdeal.exists_le_maximal c.last.isPrime.ne_top
    obtain ⟨j, hj⟩ := hmem (x := ⟨m, hm.isPrime⟩) fun j ↦
      Or.inr ((c.monotone (Fin.le_last j)).trans hle)
    have hjl : c j ≤ c.last := c.monotone (Fin.le_last j)
    rw [hj] at hjl
    exact (le_antisymm hjl hle : m = c.last.asIdeal) ▸ hm
  let := Ideal.Quotient.field c.last.asIdeal
  refine le_antisymm (Order.LTSeries.length_le_krullDim c) ?_
  rw [← height_add_ringKrullDim_quotient (K := K) c.last.asIdeal, ringKrullDim_eq_zero_of_field,
    add_zero]
  exact_mod_cast hht (Fin.last _)

end Algebra
