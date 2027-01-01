/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Large primes with prescribed multiplicative orders

For a prime `p`, a positive integer `d` and a bound `B`, some prime `ℓ > B` has the order of `p`
modulo `ℓ` divisible by `d`. In a field of characteristic `p`, for a prime `ℓ`, a ring endomorphism
fixing a primitive `ℓ`-th root of unity fixes every root of `X ^ (p ^ N) - X`, where `N` is the
order of `p` modulo `ℓ`.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

open Polynomial

-- For a prime `p` and `d > 0`, some prime `ℓ > B` has `d` dividing the order of `p` mod `ℓ`.
theorem exists_prime_lt_dvd_orderOf {p : ℕ} (hp : p.Prime) {d : ℕ} (hd : 0 < d) (B : ℕ) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ B < ℓ ∧ d ∣ orderOf (p : ZMod ℓ) := by
  obtain ⟨t, ht_ge, ht⟩ := Nat.exists_infinite_primes (B + p ^ d + d + 2)
  set N := d * t with hN
  have ht2 := ht.two_le
  have hN1 : 1 < N := by
    have : 2 ≤ d * t := le_trans ht2 (Nat.le_mul_of_pos_left t hd)
    omega
  set c := ((cyclotomic N ℤ).eval (p : ℤ)).natAbs with hc
  have hc' : p - 1 < c := sub_one_lt_natAbs_cyclotomic_eval hN1 hp.ne_one
  have hc1 : c ≠ 1 := by have := hp.two_le; omega
  set ℓ := c.minFac with hℓdef
  have hℓ : ℓ.Prime := Nat.minFac_prime hc1
  have hℓc : ℓ ∣ c := Nat.minFac_dvd c
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hroot : IsRoot (cyclotomic N (ZMod ℓ)) (p : ZMod ℓ) := by
    rw [← map_cyclotomic_int, IsRoot.def, ← Int.cast_natCast, eval_intCast_map, eq_intCast,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natCast_dvd.mpr hℓc
  obtain ⟨k, m, hℓm, hNm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : N ≠ 0) ℓ hℓ.ne_one
  have : NeZero (m : ZMod ℓ) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
  have hprim : IsPrimitiveRoot (p : ZMod ℓ) m := by
    rw [hNm] at hroot
    exact isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp hroot
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hNm
    omega
  have hp0 : (p : ZMod ℓ) ≠ 0 := by
    intro h
    rw [h] at hprim
    exact hm0 (hprim.eq_orderOf.trans (orderOf_eq_zero_iff'.mpr fun n hn h0 => by
      rw [zero_pow hn.ne'] at h0
      exact zero_ne_one h0))
  have hord : orderOf (p : ZMod ℓ) = m := hprim.eq_orderOf.symm
  have hmℓ : m ∣ ℓ - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hp0
  have hmlt : m < ℓ := by
    have := Nat.le_of_dvd (by have := hℓ.two_le; omega) hmℓ
    omega
  have hmN : m ∣ N := ⟨ℓ ^ k, by rw [hNm, mul_comm]⟩
  by_cases htℓ : t = ℓ
  · exfalso
    have hcop : Nat.Coprime m t := by
      rw [htℓ]
      exact Nat.Coprime.coprime_dvd_left hmℓ
        ((Nat.coprime_self_sub_left (by have := hℓ.two_le; omega)).mpr (Nat.coprime_one_left ℓ))
    have hmd : m ∣ d := hcop.dvd_of_dvd_mul_right hmN
    have h1 : (p : ZMod ℓ) ^ d = 1 := by
      obtain ⟨j, rfl⟩ := hmd
      rw [pow_mul, hprim.pow_eq_one, one_pow]
    have h2 : ℓ ∣ p ^ d - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos), Nat.cast_pow,
        h1, Nat.cast_one, sub_self]
    have h3 : 0 < p ^ d - 1 := by
      have : 2 ≤ p ^ d := le_trans hp.two_le (Nat.le_self_pow hd.ne' p)
      omega
    have := Nat.le_of_dvd h3 h2
    omega
  · have htm : t ∣ m := by
      have htN : t ∣ ℓ ^ k * m := hNm ▸ dvd_mul_left t d
      rcases (Nat.Prime.dvd_mul ht).mp htN with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq ht hℓ).mp (ht.dvd_of_dvd_pow h)) htℓ
      · exact h
    have htlt : t < ℓ := lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) htm) hmlt
    refine ⟨ℓ, hℓ, by omega, ?_⟩
    rw [hord]
    have hcop : Nat.Coprime d (ℓ ^ k) := by
      refine Nat.Coprime.pow_right _ ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr
        fun h => ?_)))
      have := Nat.le_of_dvd hd h
      omega
    exact hcop.dvd_of_dvd_mul_left (hNm ▸ dvd_mul_right d t)

-- In prime characteristic `p`, a ring endomorphism that fixes a primitive `ℓ`-th root of unity, for
-- a prime `ℓ`, fixes every `y` with `y ^ (p ^ N) = y`, where `N` is the order of `p` modulo `ℓ`.
theorem apply_eq_self_of_pow_eq_self_of_isPrimitiveRoot {K' : Type*} [Field K'] {p : ℕ}
    [hp : Fact p.Prime] [CharP K' p] (σ : K' →+* K') {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : K'}
    (hζ : IsPrimitiveRoot ζ ℓ) (hσζ : σ ζ = ζ) {y : K'}
    (hy : y ^ (p ^ orderOf (p : ZMod ℓ)) = y) : σ y = y := by
  classical
  set N := orderOf (p : ZMod ℓ) with hNdef
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hq1 : 1 < p ^ N := by
    have hN0 : N ≠ 0 := by
      intro h
      have hpl : (p : ZMod ℓ) ^ (ℓ - 1) = 1 := by
        refine ZMod.pow_card_sub_one_eq_one fun h0 => ?_
        have h1 : ℓ ∣ p := (ZMod.natCast_eq_zero_iff p ℓ).mp h0
        have h2 : (ℓ : K') = 0 := by
          rw [(Nat.prime_dvd_prime_iff_eq hℓ hp.out).mp h1]
          exact CharP.cast_eq_zero K' p
        have h3 := hζ.pow_eq_one
        have : (ζ - 1) ^ ℓ = 0 := by
          rw [(Nat.prime_dvd_prime_iff_eq hℓ hp.out).mp h1] at h3 ⊢
          rw [sub_pow_char, h3, one_pow, sub_self]
        have hζ1 : ζ = 1 := sub_eq_zero.mp (pow_eq_zero_iff hℓ.ne_zero |>.mp this)
        have := hζ.eq_orderOf
        rw [hζ1, orderOf_one] at this
        exact hℓ.one_lt.ne' this
      rw [orderOf_eq_zero_iff'] at h
      exact h (ℓ - 1) (by have := hℓ.two_le; omega) hpl
    exact Nat.one_lt_pow hN0 hp.out.one_lt
  -- the subfield of roots of `X ^ (p ^ N) - X`
  set T : Subfield K' := (iterateFrobenius K' p N).eqLocusField (RingHom.id K') with hT
  have hmemT : ∀ z : K', z ∈ T ↔ z ^ (p ^ N) = z := fun z => by
    rw [hT, RingHom.mem_eqLocusField, iterateFrobenius_def, RingHom.id_apply]
  have hζT : ζ ∈ T := by
    rw [hmemT]
    have h1 : (p : ZMod ℓ) ^ N = 1 := pow_orderOf_eq_one _
    have h2 : ℓ ∣ p ^ N - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hq1.le, Nat.cast_pow, h1, Nat.cast_one,
        sub_self]
    obtain ⟨j, hj⟩ := h2
    calc ζ ^ (p ^ N) = ζ ^ (p ^ N - 1) * ζ := by rw [← pow_succ, Nat.sub_add_cancel hq1.le]
      _ = ζ := by rw [hj, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  set E : Subfield K' := Subfield.closure {ζ} with hE
  have hET : E ≤ T := Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr hζT)
  -- the roots of `X ^ (p ^ N) - X` as a finite set
  have hP0 : (X ^ (p ^ N) - X : K'[X]) ≠ 0 := X_pow_sub_X_ne_zero hq1
  set S : Finset K' := (X ^ (p ^ N) - X : K'[X]).roots.toFinset with hS
  have hmemS : ∀ z : K', z ∈ S ↔ z ^ (p ^ N) = z := fun z => by
    rw [hS, Multiset.mem_toFinset, mem_roots hP0, IsRoot.def, eval_sub, eval_pow, eval_X,
      sub_eq_zero]
  have hScard : S.card ≤ p ^ N := by
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
    rw [natDegree_X_pow_sub_X hq1]
  set S' : Finset K' := S.filter (· ∈ E) with hS'
  have hES' : (E : Set K') = S' := by
    ext z
    rw [SetLike.mem_coe, Finset.mem_coe, hS', Finset.mem_filter, hmemS]
    exact ⟨fun hz => ⟨(hmemT z).mp (hET hz), hz⟩, fun hz => hz.2⟩
  have hEfin : (E : Set K').Finite := by
    rw [hES']
    exact S'.finite_toSet
  have : Finite E := hEfin.to_subtype
  let := Fintype.ofFinite E
  have : CharP E p := ⟨fun n => by
    rw [← CharP.cast_eq_zero_iff K' p n, ← map_natCast E.subtype n,
      map_eq_zero_iff E.subtype E.subtype_injective]⟩
  obtain ⟨e, -, hcardE⟩ := FiniteField.card E p
  have hcardS' : Fintype.card E = S'.card := by
    rw [← Nat.card_eq_fintype_card]
    have e : E ≃ (S' : Set K') := Equiv.subtypeEquivRight fun z => by rw [← hES']; rfl
    rw [Nat.card_congr e]
    exact Nat.card_eq_finsetCard S'
  -- `ℓ ∣ |E| - 1`, hence `N ∣ e`
  have hζE : ζ ∈ E := Subfield.subset_closure rfl
  have hζ0 : (⟨ζ, hζE⟩ : E) ≠ 0 := by
    intro h
    have : ζ = 0 := congrArg Subtype.val h
    exact hζ.ne_zero hℓ.ne_zero this
  have hpowE := FiniteField.pow_card_sub_one_eq_one _ hζ0
  have hζpow : ζ ^ (Fintype.card E - 1) = 1 := by
    simpa using congrArg Subtype.val hpowE
  have hℓE : ℓ ∣ p ^ (e : ℕ) - 1 := hcardE ▸ hζ.dvd_of_pow_eq_one _ hζpow
  have hpe : (p : ZMod ℓ) ^ (e : ℕ) = 1 := by
    have hle : 1 ≤ p ^ (e : ℕ) := Nat.one_le_pow _ _ hp.out.pos
    have := (ZMod.natCast_eq_zero_iff _ ℓ).mpr hℓE
    rwa [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at this
  have hNe : N ≤ e := Nat.le_of_dvd e.pos (orderOf_dvd_of_pow_eq_one hpe)
  have hcard_le : p ^ N ≤ S'.card := by
    rw [← hcardS', hcardE]
    exact Nat.pow_le_pow_right hp.out.pos hNe
  have hSS' : S' = S :=
    Finset.eq_of_subset_of_card_le (by rw [hS']; exact Finset.filter_subset _ _)
      (hScard.trans hcard_le)
  have hyE : y ∈ E := by
    have : y ∈ S' := hSS' ▸ (hmemS y).mpr hy
    rw [hS', Finset.mem_filter] at this
    exact this.2
  have hEσ : E ≤ σ.eqLocusField (RingHom.id K') :=
    Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr hσζ)
  exact hEσ hyE

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
