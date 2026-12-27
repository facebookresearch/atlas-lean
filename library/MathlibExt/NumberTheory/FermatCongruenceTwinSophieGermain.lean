/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Coprime.Basic
public import MathlibExt.NumberTheory.CarmichaelNumber
public import MathlibExt.NumberTheory.FermatCongruenceCoprimeModuli
public import MathlibExt.NumberTheory.FermatCongruenceTwinPrimes
public import MathlibExt.NumberTheory.SophieGermainChainFermatCongruence
public import MathlibExt.NumberTheory.SophieGermainChainLength
public import MathlibExt.NumberTheory.SophieGermainPrime
public import MathlibExt.NumberTheory.SophieGermainPrimeFermatCongruence
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.NumberTheory.Fermat

/-!
# The Alahmadi–Luca theorem on Carmichael numbers

`MetaMathlibExt.not_isCarmichaelNumber_two_pow_mul_prime_add_one` excludes Carmichael numbers
of the form `2 ^ n * p + 1` for odd primes `p`.

Takashi Agoh, *A Note on Fermat's Congruence*, INTEGERS 25 (2025), Article A31, Theorem 3.2,
quoting A. Alahmadi and F. Luca, C. R. Math. Acad. Sci. Paris 360 (2022).
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

open scoped BigOperators

private lemma divisor_two_pow_mul_prime {d n p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hd : d ∣ 2 ^ n * p) :
    ∃ a ≤ n, d = 2 ^ a ∨ d = 2 ^ a * p := by
  have hcop : (2 ^ n).Coprime p := hodd.coprime_two_left.pow_left _
  have hsplit := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr hd
  obtain ⟨a, ha, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right d (2 ^ n))
  refine ⟨a, ha, ?_⟩
  rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right d p) with h | h
  · left
    simpa only [he, h, mul_one] using hsplit.symm
  · right
    simpa only [he, h] using hsplit.symm

private lemma pow_mul_eq_neg_one {q n p : ℕ} (hq : q ∣ 2 ^ n * p + 1) :
    (2 : ZMod q) ^ n * p = -1 := by
  apply eq_neg_of_add_eq_zero_left
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
    (ZMod.natCast_eq_zero_iff _ _).mpr hq

private lemma modEq_one_of_dvd {m a : ℕ} (h : m ∣ a) : a + 1 ≡ 1 [MOD m] := by
  simpa only [zero_add] using ((Nat.modEq_zero_iff_dvd).mpr h).add_right 1

/-- A Fermat-type divisor of `2 ^ n * p + 1` is less than `2 * p`. -/
private lemma fermat_divisor_lt {b n p : ℕ} (hb : 0 < b) (hp : p.Prime) (hodd : Odd p)
    (hd : 2 ^ b + 1 ∣ 2 ^ n * p + 1) : 2 ^ b + 1 < 2 * p := by
  let f := 2 ^ b + 1
  have hf : (2 : ZMod f) ^ b = -1 := by
    simpa only [Nat.cast_one, mul_one] using
      (pow_mul_eq_neg_one (p := 1) (n := b) (q := f) (by simp [f]))
  have hn : (2 : ZMod f) ^ n * p = -1 := pow_mul_eq_neg_one hd
  obtain ⟨t, k, ht, hnk⟩ : ∃ t k : ℕ, t < b ∧ n + t = b * k := by
    have hdiv := Nat.mod_add_div n b
    have hmod := Nat.mod_lt n hb
    by_cases hr : n % b = 0
    · exact ⟨0, n / b, hb, by omega⟩
    · exact ⟨b - n % b, n / b + 1, by omega, by rw [Nat.mul_succ]; omega⟩
  have hs : (-1 : ZMod f) ^ k * p = -(2 ^ t) := calc
    _ = (2 : ZMod f) ^ (n + t) * p := by rw [hnk, pow_mul, hf]
    _ = ((2 : ZMod f) ^ n * p) * 2 ^ t := by rw [pow_add, mul_right_comm]
    _ = _ := by rw [hn, neg_one_mul]
  by_contra! hlarge
  have htBound : (2 : ℕ) ^ t ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hhalf : (2 : ℕ) ^ b = 2 ^ (b - 1) * 2 := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
  have hsmall : p + 2 ^ t < f := by
    dsimp [f]
    omega
  rw [neg_one_pow_eq_ite] at hs
  split at hs
  · have hz : ((p + 2 ^ t : ℕ) : ZMod f) = 0 := by
      push_cast
      simpa only [one_mul, ← eq_neg_iff_add_eq_zero] using hs
    exact (Nat.not_dvd_of_pos_of_lt (by positivity) hsmall) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  · have hh : (p : ZMod f) = ((2 ^ t : ℕ) : ZMod f) := by
      push_cast
      simpa only [neg_one_mul, neg_inj] using hs
    have he := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hh
    rw [Nat.mod_eq_of_lt (by omega : p < f),
      Nat.mod_eq_of_lt (by omega : (2 : ℕ) ^ t < f)] at he
    rcases t with _ | t
    · exact hp.ne_one (by simpa using he)
    · have htwo : 2 ∣ p := he.symm ▸ pow_dvd_pow 2 (by omega : 1 ≤ t + 1)
      exact hodd.not_two_dvd_nat htwo

/-- A prime factor with odd coefficient `p` has exponent congruent to `n` modulo `p`. -/
private lemma prime_dvd_exponent_gap {a b n p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hba : b ≤ a) (han : a < n) (hq : (2 ^ a * p + 1).Prime)
    (hd : 2 ^ a * p + 1 ∣ 2 ^ n * p + 1) (hf : 2 ^ b + 1 ∣ 2 ^ n * p + 1)
    (hb : ∃ k : ℕ, b = 2 ^ k) : p ∣ n - a := by
  let q := 2 ^ a * p + 1
  let f := 2 ^ b + 1
  let : Fact q.Prime := ⟨hq⟩
  have hqa : (2 : ZMod q) ^ a * p = -1 := pow_mul_eq_neg_one (dvd_refl q)
  have hqn : (2 : ZMod q) ^ n * p = -1 := pow_mul_eq_neg_one hd
  have hpow : (2 : ZMod q) ^ (n - a) = 1 := by
    have he : (2 : ZMod q) ^ (n - a) * (-1) = -1 := by
      calc
        _ = (2 : ZMod q) ^ (n - a) * ((2 : ZMod q) ^ a * p) := by rw [hqa]
        _ = _ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel han.le, hqn]
    simpa only [mul_neg_one, neg_inj] using he
  have hqgt : 2 < q := by
    have := hp.two_le
    have := Nat.one_le_two_pow (n := a)
    dsimp [q]
    nlinarith
  have htwo : (2 : ZMod q) ≠ 0 := by
    change ((2 : ℕ) : ZMod q) ≠ 0
    exact (ZMod.natCast_eq_zero_iff 2 q).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hqgt)
  have ho := ZMod.orderOf_dvd_card_sub_one htwo
  change orderOf (2 : ZMod q) ∣ 2 ^ a * p + 1 - 1 at ho
  rw [Nat.add_sub_cancel] at ho
  obtain ⟨j, -, hj | hj⟩ := divisor_two_pow_mul_prime hp hodd ho
  · have hjq : q ∣ 2 ^ (2 ^ j) - 1 := by
      have hz := pow_orderOf_eq_one (2 : ZMod q)
      rw [hj] at hz
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hz, sub_self]
    have hja : a < 2 ^ j := by
      by_contra! h
      have hpowLe := Nat.pow_le_pow_right (by decide : 0 < 2) h
      have hqLe : 2 ^ a ≤ q := by
        dsimp [q]
        exact Nat.le_add_right_of_le (Nat.le_mul_of_pos_right _ hp.pos)
      have hpos : 0 < (2 : ℕ) ^ (2 ^ j) - 1 := by
        have := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (pow_ne_zero j (by decide : (2 : ℕ) ≠ 0))
        omega
      have hle := Nat.le_of_dvd hpos hjq
      omega
    have hperiod : (2 : ZMod f) ^ (2 ^ j) = 1 := by
      have hfb : (2 : ZMod f) ^ b = -1 := by
        simpa only [Nat.cast_one, mul_one] using
          (pow_mul_eq_neg_one (p := 1) (n := b) (q := f) (by simp [f]))
      obtain ⟨k, rfl⟩ := hb
      have hkj : k + 1 ≤ j := by
        by_contra! hh
        exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j ≤ k)))
          (hba.trans_lt hja)
      have hperiod : (2 : ZMod f) ^ (2 ^ (k + 1)) = 1 := by
        rw [pow_succ (2 : ℕ) k, pow_mul, hfb, neg_one_sq]
      exact orderOf_dvd_iff_pow_eq_one.mp
        ((orderOf_dvd_of_pow_eq_one hperiod).trans (pow_dvd_pow 2 hkj))
    have hgap := orderOf_dvd_of_pow_eq_one hpow
    rw [hj] at hgap
    have hfa : (2 : ZMod f) ^ (n - a) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one hperiod).trans hgap)
    have hfn : (2 : ZMod f) ^ n * p = -1 := pow_mul_eq_neg_one hf
    have hfq : f ∣ q := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      change ((2 ^ a * p + 1 : ℕ) : ZMod f) = 0
      rw [← Nat.sub_add_cancel han.le, pow_add, hfa, one_mul] at hfn
      push_cast
      rw [hfn, neg_add_cancel]
    have hfgt : 1 < f := Nat.lt_add_of_pos_left (by positivity)
    have hflt : f < q := by
      have hle := Nat.pow_le_pow_right (by decide : 0 < 2) hba
      have hlt : (2 : ℕ) ^ a < 2 ^ a * p :=
        lt_mul_of_one_lt_right (by positivity) hp.one_lt
      exact Nat.add_lt_add_right (hle.trans_lt hlt) 1
    exact (hflt.ne ((hq.dvd_iff_eq hfgt.ne').mp hfq).symm).elim
  · exact (hj ▸ dvd_mul_left p (2 ^ j) : p ∣ orderOf (2 : ZMod q)).trans
      (orderOf_dvd_of_pow_eq_one hpow)

/-- The product of a nonempty set of Fermat numbers is bounded by the square of its maximum. -/
private lemma prod_fermat_lt_sq {F : Finset ℕ} (hne : F.Nonempty)
    (hF : ∀ f ∈ F, ∃ k, f = Nat.fermatNumber k) :
    (∏ f ∈ F, f) < F.max' hne ^ 2 := by
  obtain ⟨k, hk⟩ := hF _ (Finset.max'_mem F hne)
  have hsub : F ⊆ (Finset.range (k + 1)).image Nat.fermatNumber := by
    intro f hf
    obtain ⟨j, hj⟩ := hF f hf
    have hle : j ≤ k := Nat.fermatNumber_strictMono.le_iff_le.mp
      (hj ▸ hk ▸ Finset.le_max' F f hf)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), hj.symm⟩
  calc
    (∏ f ∈ F, f) ≤ ∏ f ∈ (Finset.range (k + 1)).image Nat.fermatNumber, f :=
      Finset.prod_le_prod_of_subset_of_one_le hsub fun f hf _ ↦ by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hf
        exact (Nat.two_lt_fermatNumber j).le.trans' (by decide)
    _ = (Nat.fermatNumber k - 2) * Nat.fermatNumber k := by
      rw [Finset.prod_image Nat.fermatNumber_injective.injOn, Finset.prod_range_succ,
        Nat.prod_fermatNumber]
    _ < F.max' hne ^ 2 := by
      rw [hk, pow_two]
      have := Nat.two_lt_fermatNumber k
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

private lemma fourth_power_le_two_pow {p : ℕ} (hp : 32 ≤ p) : (2 * p) ^ 4 ≤ 2 ^ p := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    have hscale : 8 * (2 * (p + 1)) ≤ 9 * (2 * p) := by omega
    have hpow : (8 : ℕ) ^ 4 * (2 * (p + 1)) ^ 4 ≤ 9 ^ 4 * (2 * p) ^ 4 := by
      simpa only [← mul_pow] using Nat.pow_le_pow_left hscale 4
    have hnum : (9 : ℕ) ^ 4 ≤ 2 * 8 ^ 4 := by decide
    have hstep : (2 * (p + 1)) ^ 4 ≤ 2 * (2 * p) ^ 4 := by
      refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < (8 : ℕ) ^ 4)
      calc
        _ ≤ 9 ^ 4 * (2 * p) ^ 4 := hpow
        _ ≤ 8 ^ 4 * (2 * (2 * p) ^ 4) := by
          rw [← mul_assoc, mul_comm (8 ^ 4) 2]
          exact Nat.mul_le_mul_right _ hnum
    rw [pow_succ (2 : ℕ) p, mul_comm (2 ^ p) 2]
    exact hstep.trans (Nat.mul_le_mul_left 2 ih)

private lemma small_fermat_product :
    ∀ F ∈ ({3, 5, 17} : Finset ℕ).powerset, ∀ p : Fin 32,
      Nat.Prime p.val → Odd p.val → F.Nonempty → (∀ f ∈ F, f < 2 * p.val) →
      (∏ f ∈ F, f) ≡ 1 [MOD p.val] → p.val = 7 ∧ F = {3, 5} := by
  decide

end Helpers

open scoped BigOperators in
/-- **Alahmadi–Luca theorem on Carmichael numbers.** For every natural number $n$ and every odd
prime $p$, the number $2^n p + 1$ is not a Carmichael number.

Source: Takashi Agoh, *A Note on Fermat's Congruence*, INTEGERS 25 (2025), Article A31,
Theorem 3.2, quoting A. Alahmadi and F. Luca, C. R. Math. Acad. Sci. Paris 360 (2022)
(`integers-2025-A31-thm-3-2`). -/
public theorem not_isCarmichaelNumber_two_pow_mul_prime_add_one (n : ℕ) {p : ℕ}
    (hp : p.Prime) (hodd : Odd p) : ¬Nat.IsCarmichaelNumber (2 ^ n * p + 1) := by
  intro hCarmichael
  classical
  let N := 2 ^ n * p + 1
  let S := N.primeFactors
  have hN := hCarmichael.1
  obtain ⟨hSquarefree, hKorselt, hComposite⟩ :=
    (Nat.isCarmichaelNumber_iff_korselt N hN).mp hCarmichael
  have hprod : (∏ q ∈ S, q) = N := Nat.prod_primeFactors_of_squarefree hSquarefree
  have hprime {q : ℕ} (hq : q ∈ S) : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hdvd {q : ℕ} (hq : q ∈ S) : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have hshape (q : ℕ) : ∃ a ≤ n, q ∈ S → q = 2 ^ a + 1 ∨ q = 2 ^ a * p + 1 := by
    by_cases hq : q ∈ S
    · have hdiv := hKorselt q (hprime hq) (hdvd hq)
      change q - 1 ∣ 2 ^ n * p + 1 - 1 at hdiv
      rw [Nat.add_sub_cancel] at hdiv
      obtain ⟨a, ha, he⟩ := divisor_two_pow_mul_prime hp hodd hdiv
      have hq1 := (hprime hq).two_le
      refine ⟨a, ha, fun _ ↦ ?_⟩
      rcases he with he | he
      · left; omega
      · right; omega
    · exact ⟨0, Nat.zero_le _, fun hm ↦ (hq hm).elim⟩
  choose e hen he using hshape
  have hne : (S.image e).Nonempty := by
    obtain ⟨q, hq, hqN⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
    exact ⟨e q, Finset.mem_image.mpr ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqN, by omega⟩, rfl⟩⟩
  let a := (S.image e).min' hne
  have hmin {q : ℕ} (hq : q ∈ S) : a ≤ e q :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem e hq)
  obtain ⟨q₀, hq₀, he₀⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
  change e q₀ = a at he₀
  have hproper {q : ℕ} (hq : q ∈ S) (hm : q = 2 ^ e q * p + 1) : e q < n := by
    refine (hen q).lt_of_ne fun h ↦ hComposite ?_
    have hqN : q = N := by simpa only [h, N] using hm
    exact hqN ▸ hprime hq
  have hlt : a < n := by
    refine (he₀ ▸ hen q₀ : a ≤ n).lt_of_ne fun h ↦ hComposite ?_
    have hall (q : ℕ) (hq : q ∈ S) : q = 2 ^ n + 1 := by
      have heq : e q = n := (hen q).antisymm (h ▸ hmin hq)
      rcases he q hq with hq' | hq'
      · simpa only [heq] using hq'
      · exact (heq.not_lt (hproper hq hq')).elim
    have hsingle : S = {2 ^ n + 1} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hall q₀ hq₀ ▸ hq₀, hall⟩
    rw [hsingle, Finset.prod_singleton, ← hall q₀ hq₀] at hprod
    exact hprod ▸ hprime hq₀
  -- The product modulo the next power of two forces two factors at the least exponent.
  have hpair : ∃ q ∈ S, q ≠ q₀ ∧ e q = a := by
    by_contra! h
    have hsingle := Nat.prod_modEq_single (a := q₀) (s := S) (f := id)
      (n := 2 ^ (a + 1)) (fun hn ↦ (hn hq₀).elim) (fun q hq hneq ↦ by
        have hd : 2 ^ (a + 1) ∣ (2 : ℕ) ^ e q :=
          pow_dvd_pow 2 (by have := hmin hq; have := h q hq hneq; omega)
        change q ≡ 1 [MOD 2 ^ (a + 1)]
        rcases he q hq with heq | heq
        · rw [heq]
          exact modEq_one_of_dvd hd
        · rw [heq]
          exact modEq_one_of_dvd (dvd_mul_of_dvd_left hd p))
    change (∏ q ∈ S, q) ≡ q₀ [MOD 2 ^ (a + 1)] at hsingle
    rw [hprod] at hsingle
    have hn : N ≡ 1 [MOD 2 ^ (a + 1)] :=
      modEq_one_of_dvd (dvd_mul_of_dvd_left (pow_dvd_pow 2 hlt) p)
    have hm := hsingle.symm.trans hn
    have hbad {d : ℕ} (ho : Odd d) (heq : q₀ = 2 ^ a * d + 1) : False := by
      rw [heq] at hm
      have hdiv := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 hm)
      rw [pow_succ] at hdiv
      exact ho.not_two_dvd_nat (Nat.dvd_of_mul_dvd_mul_left (by positivity) hdiv)
    rcases he q₀ hq₀ with hq | hq
    · exact hbad (d := 1) (by decide) (by simpa only [he₀, mul_one] using hq)
    · exact hbad hodd (by simpa only [he₀] using hq)
  obtain ⟨q₁, hq₁, hne₁, he₁⟩ := hpair
  let fmin := 2 ^ a + 1
  let qmin := 2 ^ a * p + 1
  have hboth : (fmin ∈ S ∧ e fmin = a) ∧ (qmin ∈ S ∧ e qmin = a) := by
    rcases he q₀ hq₀ with h₀ | h₀ <;> rcases he q₁ hq₁ with h₁ | h₁
    all_goals rw [he₀] at h₀; rw [he₁] at h₁
    · exact (hne₁ (h₁.trans h₀.symm)).elim
    · change q₀ = fmin at h₀
      change q₁ = qmin at h₁
      exact ⟨h₀ ▸ ⟨hq₀, he₀⟩, h₁ ▸ ⟨hq₁, he₁⟩⟩
    · change q₁ = fmin at h₁
      change q₀ = qmin at h₀
      exact ⟨h₁ ▸ ⟨hq₁, he₁⟩, h₀ ▸ ⟨hq₀, he₀⟩⟩
    · exact (hne₁ (h₁.trans h₀.symm)).elim
  obtain ⟨⟨hfS, hfExp⟩, ⟨hqS, hqExp⟩⟩ := hboth
  have hapos : 0 < a := by
    by_contra! h
    have hq : (2 ^ a * p + 1).Prime := hprime hqS
    rw [show a = 0 by omega, pow_zero, one_mul] at hq
    have heven : Even (p + 1) := hodd.add_odd (by decide)
    exact hp.ne_one (by have := (hq.dvd_iff_eq (by decide)).mp heven.two_dvd; omega)
  obtain ⟨k₀, hk₀⟩ := Nat.pow_of_pow_add_prime one_lt_two hapos.ne' (hprime hfS)
  let F := S.filter fun q ↦ q = 2 ^ e q + 1
  let Q := S.filter fun q ↦ q ≠ 2 ^ e q + 1
  have hfMem : fmin ∈ F := by
    refine Finset.mem_filter.mpr ⟨hfS, ?_⟩
    rw [hfExp]
  have hqMem : qmin ∈ Q := by
    refine Finset.mem_filter.mpr ⟨hqS, ?_⟩
    rw [hqExp]
    have h : (2 : ℕ) ^ a < 2 ^ a * p := lt_mul_of_one_lt_right (by positivity) hp.one_lt
    exact (Nat.add_lt_add_right h 1).ne'
  have hFprime {f : ℕ} (hf : f ∈ F) : f.Prime := hprime (Finset.mem_filter.mp hf).1
  have hFform {f : ℕ} (hf : f ∈ F) : f = 2 ^ e f + 1 := (Finset.mem_filter.mp hf).2
  have hFsmall {f : ℕ} (hf : f ∈ F) : f < 2 * p := by
    have h := hdvd (Finset.mem_filter.mp hf).1
    rw [hFform hf] at h ⊢
    exact fermat_divisor_lt (hapos.trans_le (hmin (Finset.mem_filter.mp hf).1)) hp hodd h
  have hFfermat (f : ℕ) (hf : f ∈ F) : ∃ k, f = Nat.fermatNumber k := by
    have h := hFprime hf
    rw [hFform hf] at h
    obtain ⟨k, hk⟩ := Nat.pow_of_pow_add_prime one_lt_two
      (hapos.trans_le (hmin (Finset.mem_filter.mp hf).1)).ne' h
    exact ⟨k, by rw [hFform hf, hk, Nat.fermatNumber]⟩
  have hQform {q : ℕ} (hq : q ∈ Q) : q = 2 ^ e q * p + 1 :=
    (he q (Finset.mem_filter.mp hq).1).resolve_left (Finset.mem_filter.mp hq).2
  have hQgap {q : ℕ} (hq : q ∈ Q) : p ∣ n - e q := by
    have hqs := (Finset.mem_filter.mp hq).1
    have hpr := hprime hqs
    have hd := hdvd hqs
    rw [hQform hq] at hpr hd
    exact prime_dvd_exponent_gap hp hodd (hmin hqs) (hproper hqs (hQform hq)) hpr hd
      (hdvd hfS) ⟨k₀, hk₀⟩
  have hgapMin : p ∣ n - a := by
    have h := hQgap hqMem
    rwa [hqExp] at h
  have hpn : p ≤ n := (Nat.le_of_dvd (by omega) hgapMin).trans (Nat.sub_le _ _)
  have hqLarge {q : ℕ} (hq : q ∈ Q) (hneq : q ≠ qmin) : p ≤ e q := by
    have hlt' : a < e q := by
      refine (hmin (Finset.mem_filter.mp hq).1).lt_of_ne fun heq ↦ hneq ?_
      rw [hQform hq, ← heq]
    have hdiv : p ∣ e q - a := by
      have h := Nat.dvd_sub hgapMin (hQgap hq)
      rwa [show n - a - (n - e q) = e q - a by have := hen q; omega] at h
    exact (Nat.le_of_dvd (by omega) hdiv).trans (Nat.sub_le _ _)
  let A := ∏ f ∈ F, f
  let B := ∏ q ∈ Q, q
  have hAB : A * B = N :=
    (Finset.prod_filter_mul_prod_filter_not S (fun q ↦ q = 2 ^ e q + 1) id).trans hprod
  have hAmod : A ≡ 1 [MOD p] := by
    have hBmod : B ≡ 1 [MOD p] := Nat.ModEq.prod_one fun q hq ↦ by
      rw [hQform hq]
      exact modEq_one_of_dvd (dvd_mul_left p (2 ^ e q))
    have h := (Nat.ModEq.refl A).mul hBmod
    rw [hAB, mul_one] at h
    exact h.symm.trans (modEq_one_of_dvd (dvd_mul_left p (2 ^ n)))
  -- Only the factor at the least exponent can contribute modulo `2 ^ p`.
  have hmod : A * qmin ≡ 1 [MOD 2 ^ p] := by
    have hBmod : B ≡ qmin [MOD 2 ^ p] :=
      Nat.prod_modEq_single (s := Q) (f := id) (fun h ↦ (h hqMem).elim) fun q hq hneq ↦ by
        change q ≡ 1 [MOD 2 ^ p]
        rw [hQform hq]
        exact modEq_one_of_dvd (dvd_mul_of_dvd_left (pow_dvd_pow 2 (hqLarge hq hneq)) p)
    have h := (Nat.ModEq.refl A).mul hBmod
    rw [hAB] at h
    exact h.symm.trans (modEq_one_of_dvd (dvd_mul_of_dvd_left (pow_dvd_pow 2 hpn) p))
  have hApos : 0 < A := Finset.prod_pos fun f hf ↦ (hFprime hf).pos
  have hA : A < (2 * p) ^ 2 := by
    let hneF : F.Nonempty := ⟨_, hfMem⟩
    exact (prod_fermat_lt_sq hneF hFfermat).trans
      (Nat.pow_lt_pow_left (hFsmall (Finset.max'_mem F hneF)) (by decide))
  have hsmall : p < 32 := by
    by_contra! hpLarge
    have hf : 2 ^ a + 1 < 2 * p := hFsmall hfMem
    have hqmin : qmin < (2 * p) ^ 2 := calc
      _ ≤ (2 * p) * p + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right p (by omega)) 1
      _ < _ := by nlinarith [Nat.mul_pos hp.pos hp.pos]
    have hprodLt : A * qmin < 2 ^ p := calc
      _ < (2 * p) ^ 2 * (2 * p) ^ 2 := Nat.mul_lt_mul_of_lt_of_lt hA hqmin
      _ = (2 * p) ^ 4 := by rw [← pow_add]
      _ ≤ 2 ^ p := fourth_power_le_two_pow hpLarge
    have heq : A * qmin = 1 := by
      change (A * qmin) % 2 ^ p = 1 % 2 ^ p at hmod
      rwa [Nat.mod_eq_of_lt hprodLt, Nat.mod_eq_of_lt (one_lt_pow₀ one_lt_two hp.ne_zero)]
        at hmod
    have hqgt : 1 < qmin := Nat.lt_add_of_pos_left (by positivity)
    have := Nat.le_mul_of_pos_left qmin hApos
    omega
  have hsubset : F ⊆ {3, 5, 17} := by
    intro f hf
    obtain ⟨k, rfl⟩ := hFfermat f hf
    have hlt' := hFsmall hf
    have hk : k < 3 := by
      by_contra! h
      have hle := Nat.fermatNumber_mono h
      have h257 : Nat.fermatNumber 3 = 257 := rfl
      omega
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  obtain ⟨hp7, hF35⟩ := small_fermat_product F (Finset.mem_powerset.mpr hsubset)
    ⟨p, hsmall⟩ hp hodd ⟨_, hfMem⟩ (fun f hf ↦ hFsmall hf) hAmod
  have h3 : 3 ∈ F := by rw [hF35]; decide
  have he3 := hFform h3
  have ha : a = 1 := by
    have hle := hmin (Finset.mem_filter.mp h3).1
    have heq : (2 : ℕ) ^ e 3 = 2 ^ 1 := by omega
    have he1 := (Nat.pow_right_injective (le_rfl : 2 ≤ (2 : ℕ))) heq
    omega
  change p = 7 at hp7
  have h15 : (2 ^ a * p + 1).Prime := hprime hqS
  rw [hp7, ha] at h15
  exact (by decide : ¬Nat.Prime 15) h15

end

end MetaMathlibExt
