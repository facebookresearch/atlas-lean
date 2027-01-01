/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.RingTheory.RegularLocalRing.UFD

/-!
# Integral closedness of regular local rings

A regular local ring is integrally closed in its fraction field (`regular_normal`).
-/

open IsLocalRing
open scoped nonZeroDivisors

namespace DirectSummandAux.Internal

variable {R : Type*} [CommRing R]

private theorem dvd_of_bounded_powers [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    {a b : R} (hb : b ≠ 0) (h : ∀ n : ℕ, b ^ n ∣ b * a ^ n) : b ∣ a := by
  let f := algebraMap R (FractionRing R)
  have hb' : f b ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective R _)).mpr hb
  have hi : IsAlmostIntegral R (f a / f b) := by
    refine ⟨b, mem_nonZeroDivisors_of_ne_zero hb, fun n => ?_⟩
    obtain ⟨d, hd⟩ := h n
    refine ⟨d, ?_⟩
    rw [Algebra.smul_def, div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero n hb')]
    change f d * f b ^ n = f b * f a ^ n
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, hd, mul_comm d]
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi.isIntegral
  refine ⟨z, IsFractionRing.injective R (FractionRing R) ?_⟩
  rw [map_mul, hz, mul_comm]
  exact ((eq_div_iff hb').mp rfl).symm

private theorem closed_of_bounded_powers [IsDomain R]
    (h : ∀ a b : R, b ≠ 0 → (∀ n : ℕ, b ^ n ∣ b * a ^ n) → b ∣ a) :
    IsIntegrallyClosed R := by
  refine (isIntegrallyClosed_iff (FractionRing R)).mpr fun {z} hz => ?_
  obtain ⟨b, hb, H⟩ := hz.isAlmostIntegral
  obtain ⟨a, ha⟩ := H 1
  rw [pow_one, Algebra.smul_def] at ha
  have hinj := IsFractionRing.injective R (FractionRing R)
  obtain ⟨c, hc⟩ := h a b (nonZeroDivisors.ne_zero hb) fun n => by
    obtain ⟨d, hd⟩ := H n
    rw [Algebra.smul_def] at hd
    refine ⟨d, hinj ?_⟩
    simp only [map_mul, map_pow, ha, hd, mul_pow]
    ring
  rw [hc, map_mul] at ha
  exact ⟨c, mul_left_cancel₀ (map_ne_zero_of_mem_nonZeroDivisors _ hinj hb) ha⟩

private theorem cancel_prime_pow [IsDomain R] {x b c : R} (hx : Prime x) (hb : ¬ x ∣ b)
    (n : ℕ) (h : b ∣ x ^ n * c) : b ∣ c := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    apply ih
    obtain ⟨d, hd⟩ := h
    rw [pow_succ', mul_assoc] at hd
    have hxd : x ∣ b * d := hd ▸ dvd_mul_right x (x ^ n * c)
    obtain ⟨k, rfl⟩ := (hx.dvd_or_dvd hxd).resolve_left hb
    exact ⟨k, mul_left_cancel₀ hx.ne_zero (hd.trans (mul_left_comm b x k))⟩

variable [IsRegularLocalRing R]

private theorem parameter_quotient {x : R} (hx : x ∈ maximalIdeal R)
    (hx' : x ∉ maximalIdeal R ^ 2) :
    ∃ _h : IsRegularLocalRing (R ⧸ Ideal.span {x}),
      (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 = (maximalIdeal R).spanFinrank := by
  have := IsRegularLocalRing.isDomain R
  have h0 : x ≠ 0 := fun e => hx' (e ▸ Ideal.zero_mem _)
  have : Nontrivial (R ⧸ Ideal.span {x}) :=
    Ideal.Quotient.nontrivial_iff.mpr (Ideal.span_singleton_ne_top hx)
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {x}))
    Ideal.Quotient.mk_surjective
  have hmin : ∀ p ∈ minimalPrimes R, x ∉ p := by
    simp [IsDomain.minimalPrimes_eq_singleton_bot, h0]
  obtain ⟨h, e⟩ :=
    IsRegularLocalRing.quotient_span_singleton_of_notMem_sq_of_forall_minimalPrimes_notMem
      R hx hx' hmin
  exact ⟨h, e⟩

private theorem parameter_prime {x : R} (hx : x ∈ maximalIdeal R)
    (hx' : x ∉ maximalIdeal R ^ 2) : Prime x := by
  obtain ⟨h, -⟩ := parameter_quotient hx hx'
  have h0 : x ≠ 0 := fun e => hx' (e ▸ Ideal.zero_mem _)
  exact (Ideal.span_singleton_prime h0).mp ((Ideal.Quotient.isDomain_iff_prime _).mp
    (IsRegularLocalRing.isDomain _))

private theorem exists_parameter_avoiding (hd : 1 < (maximalIdeal R).spanFinrank)
    {b : R} (hb : b ≠ 0) : ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ ¬ x ∣ b := by
  classical
  have := IsRegularLocalRing.isDomain R
  have dim : 1 < ringKrullDim R := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal]
    exact_mod_cast hd
  let p := Ideal.span {b}
  let m := maximalIdeal R
  have fin := p.finite_minimalPrimes_of_isNoetherianRing.insert (m ^ 2)
  have not_sub : ¬ (m : Set R) ⊆ ⋃ I ∈ (fin.toFinset : Set (Ideal R)), (I : Set R) := by
    intro H
    have primes : ∀ I ∈ fin.toFinset, I ≠ m ^ 2 → I ≠ m ^ 2 → I.IsPrime := by
      intro I hi hi' _
      exact ((Set.mem_insert_iff.mp (fin.mem_toFinset.mp hi)).resolve_left hi').isPrime
    obtain ⟨I, hi, hle⟩ := (Ideal.subset_union_prime (f := id) _ _ primes).mp H
    rcases Set.mem_insert_iff.mp (fin.mem_toFinset.mp hi) with rfl | hi
    · obtain ⟨x, hx, hx', -⟩ := exists_mem_maximalIdeal_notMem_sq_forall_minimalPrimes_notMem R
        (zero_lt_one.trans dim)
      exact hx' (hle hx)
    · have he : I = m := (le_maximalIdeal hi.isPrime.ne_top).antisymm hle
      have := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes p I hi
      rw [he] at this
      rw [← maximalIdeal_height_eq_ringKrullDim] at dim
      exact dim.not_ge (WithBot.coe_le_coe.mpr this)
  rw [fin.coe_toFinset] at not_sub
  obtain ⟨x, hx, hout⟩ := Set.not_subset.mp not_sub
  have hx' : x ∉ m ^ 2 := fun h => hout (Set.mem_biUnion (Set.mem_insert _ _) h)
  refine ⟨x, hx, hx', fun h => ?_⟩
  have hp := parameter_prime hx hx'
  have : (Ideal.span {x}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hmin : Ideal.span {x} ∈ p.minimalPrimes :=
    Ideal.mem_minimalPrimes_of_height_le
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr h))
      ((Ideal.height_span_singleton_le_one hp.not_isUnit).trans
        (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_of_ne_zero hb)))
  exact hout (Set.mem_biUnion (Set.mem_insert_of_mem _ hmin) (Ideal.mem_span_singleton_self x))

section Intersection

omit [IsRegularLocalRing R] in
private theorem dvd_mod_iff {a b x : R} :
    Ideal.Quotient.mk (Ideal.span {x}) b ∣ Ideal.Quotient.mk (Ideal.span {x}) a ↔
      a ∈ Ideal.span {b, x} := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hz
    obtain ⟨v, hv⟩ := hz
    exact Ideal.mem_span_pair.mpr ⟨u, v, by linear_combination -hv⟩
  · intro ha
    obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.mp ha
    refine ⟨Ideal.Quotient.mk _ u, ?_⟩
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨v, by ring⟩

omit [IsRegularLocalRing R] in
private theorem cancel_parameter [IsDomain R] {x b y c : R}
    (hx : Prime x) (hb : ¬ x ∣ b) [IsDomain (R ⧸ Ideal.span {x})]
    (hy : Prime (Ideal.Quotient.mk (Ideal.span {x}) y))
    (hb' : ¬ Ideal.Quotient.mk (Ideal.span {x}) y ∣ Ideal.Quotient.mk (Ideal.span {x}) b)
    (n : ℕ) (hc : x * c ∈ Ideal.span {b, x + y ^ n}) : c ∈ Ideal.span {b, x + y ^ n} := by
  let q := Ideal.Quotient.mk (Ideal.span {x})
  have qx : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  obtain ⟨u, v, hv⟩ := Ideal.mem_span_pair.mp hc
  have h : q b ∣ q y ^ n * q v := by
    have e := congrArg q hv
    simp only [map_add, map_mul, map_pow, qx, zero_add, zero_mul] at e
    exact ⟨-q u, by linear_combination e⟩
  have hv' : v ∈ Ideal.span {b, x} := dvd_mod_iff.mp (cancel_prime_pow hy hb' n h)
  obtain ⟨r, s, rfl⟩ := Ideal.mem_span_pair.mp hv'
  have hd : b ∣ x ^ 1 * (c - s * (x + y ^ n)) := by
    refine ⟨u + r * (x + y ^ n), ?_⟩
    linear_combination -hv
  obtain ⟨w, hw⟩ := cancel_prime_pow hx hb 1 hd
  exact Ideal.mem_span_pair.mpr ⟨w, s, by linear_combination -hw⟩

omit [IsRegularLocalRing R] in
private theorem specialization [IsNoetherianRing R] [IsLocalRing R] {x b y a : R}
    (hy : y ∈ maximalIdeal R) (ha : ∀ n : ℕ, a ∈ Ideal.span {b, x + y ^ (n + 2)}) :
    a ∈ Ideal.span {b, x} := by
  let I := Ideal.span {b, x}
  let q := Ideal.Quotient.mk I
  by_cases ht : I = ⊤
  · exact (show a ∈ I from ht.symm ▸ Submodule.mem_top)
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr ht
  have := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have qx : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have qb : q b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have qy : q y ∈ maximalIdeal (R ⧸ I) := by
    rw [← map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective]
    exact Ideal.mem_map_of_mem q hy
  have he : q a ∈ ⨅ n : ℕ, maximalIdeal (R ⧸ I) ^ n := by
    refine Ideal.mem_iInf.mpr fun n => ?_
    obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.mp (ha n)
    rw [← e, map_add, map_mul, map_mul, map_add, map_pow, qx, qb, mul_zero, zero_add, zero_add]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (Nat.le_add_right n 2)
      (Ideal.pow_mem_pow qy _))
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top,
    Ideal.mem_bot] at he
  exact Ideal.Quotient.eq_zero_iff_mem.mp he

omit [IsRegularLocalRing R] in
private theorem intersection [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    {x b y a : R} (hxm : x ∈ maximalIdeal R) (hx : Prime x) (hb : ¬ x ∣ b)
    [IsDomain (R ⧸ Ideal.span {x})] (hym : y ∈ maximalIdeal R)
    (hy : Prime (Ideal.Quotient.mk (Ideal.span {x}) y))
    (hb' : ¬ Ideal.Quotient.mk (Ideal.span {x}) y ∣ Ideal.Quotient.mk (Ideal.span {x}) b)
    (ha : ∀ n : ℕ, a ∈ Ideal.span {b, x + y ^ (n + 2)}) : b ∣ a := by
  let J : Ideal R := ⨅ n : ℕ, Ideal.span {b, x + y ^ (n + 2)}
  have hJ : J ≤ Ideal.span {b} := by
    refine Submodule.le_of_le_smul_of_le_jacobson (I := maximalIdeal R)
      (IsNoetherian.noetherian _) ?_ ?_
    · rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    intro z hz
    have hall := Ideal.mem_iInf.mp hz
    obtain ⟨u, v, he⟩ := Ideal.mem_span_pair.mp (specialization hym hall)
    have hv : v ∈ J := by
      refine Ideal.mem_iInf.mpr fun n => cancel_parameter hx hb hy hb' _ ?_
      have e : x * v = z - u * b := by linear_combination he
      rw [e]
      exact sub_mem (hall n) (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    rw [← he, Ideal.smul_eq_mul]
    exact Submodule.add_mem_sup (Ideal.mem_span_singleton.mpr (dvd_mul_left _ _))
      (by rw [mul_comm v]; exact Ideal.mul_mem_mul hxm hv)
  exact Ideal.mem_span_singleton.mp (hJ (Ideal.mem_iInf.mpr ha))

end Intersection

/-- A regular local ring is integrally closed. -/
public theorem regular_normal (R : Type*) [CommRing R] [IsRegularLocalRing R] :
    IsIntegrallyClosed R := by
  induction hd : (maximalIdeal R).spanFinrank using Nat.strong_induction_on generalizing R with
  | ind d ih =>
    have := IsRegularLocalRing.isDomain R
    by_cases hl : d ≤ 2
    · have := IsRegularLocalRing.uniqueFactorizationMonoid_of_ringKrullDim_le_two R (by
        rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, hd]
        exact_mod_cast hl)
      infer_instance
    apply closed_of_bounded_powers
    intro a b hb H
    obtain ⟨x, hx, hx', hxb⟩ := exists_parameter_avoiding (by omega) hb
    let q := Ideal.Quotient.mk (Ideal.span {x})
    obtain ⟨hreg, hdim⟩ := parameter_quotient hx hx'
    have := IsRegularLocalRing.isDomain (R ⧸ Ideal.span {x})
    have hqb : q b ≠ 0 := fun e => hxb (Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp e))
    obtain ⟨z, hz, hz', hzb⟩ := exists_parameter_avoiding (by omega) hqb
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hym : y ∈ maximalIdeal R := fun hu => (parameter_prime hz hz').not_isUnit (hu.map q)
    apply intersection hx (parameter_prime hx hx') hxb hym (parameter_prime hz hz') hzb
    intro n
    let t := x + y ^ (n + 2)
    have ht : t ∈ maximalIdeal R := add_mem hx (Ideal.pow_mem_of_mem _ hym _ (by omega))
    have ht' : t ∉ maximalIdeal R ^ 2 := by
      intro ht2
      have hy2 : y ^ (n + 2) ∈ maximalIdeal R ^ 2 :=
        Ideal.pow_le_pow_right (by omega : 2 ≤ n + 2) (Ideal.pow_mem_pow hym _)
      exact hx' (by simpa [t] using sub_mem ht2 hy2)
    have htb : ¬ t ∣ b := by
      intro he
      apply hzb
      have he' : q t ∣ q b := map_dvd q he
      have eq : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      simp only [t, map_add, eq, zero_add, map_pow] at he'
      exact (dvd_pow_self _ (by omega : n + 2 ≠ 0)).trans he'
    obtain ⟨hreg', hdim'⟩ := parameter_quotient ht ht'
    have := IsRegularLocalRing.isDomain (R ⧸ Ideal.span {t})
    have := ih (maximalIdeal (R ⧸ Ideal.span {t})).spanFinrank (by omega)
      (R ⧸ Ideal.span {t}) rfl
    apply dvd_mod_iff.mp
    apply dvd_of_bounded_powers
    · intro he
      exact htb (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he))
    · intro i
      simpa only [map_pow, map_mul] using map_dvd (Ideal.Quotient.mk (Ideal.span {t})) (H i)

end DirectSummandAux.Internal
