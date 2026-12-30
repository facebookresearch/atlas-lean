/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Comparing prime powers by divisibility of `x ^ t - 1`

Let `a = p ^ i` and `b = q ^ j` be positive powers (`i, j > 0`) of two distinct primes `p` and `q`.
If, for every `t`, every `m` coprime to `p * q` that divides `b ^ t - 1` also divides `a ^ t - 1`,
then `b ≤ a`.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

private theorem pow_mul_lt_succ_pow {a t : ℕ} (ht : 1 ≤ t) :
    a ^ (t - 1) * (a + t) ≤ (a + 1) ^ t := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | htp
    · simp
    have ih := ih htp
    rw [pow_succ, Nat.add_sub_cancel]
    calc a ^ t * (a + (t + 1)) ≤ a ^ (t - 1) * ((a + t) * (a + 1)) := by
          rw [show t = t - 1 + 1 by omega, pow_succ]
          rw [show t - 1 + 1 = t by omega]
          nlinarith [Nat.zero_le (a ^ (t - 1))]
      _ = a ^ (t - 1) * (a + t) * (a + 1) := by ring
      _ ≤ (a + 1) ^ t * (a + 1) := Nat.mul_le_mul_right _ ih

private theorem not_dvd_geom_sum {p b t : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ b) (ht : t.Prime)
    (hpt : p < t) : ¬ p ∣ ∑ i ∈ Finset.range t, b ^ i := by
  have : Fact p.Prime := ⟨hp⟩
  intro hdvd
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum] at hdvd
  simp only [Nat.cast_pow] at hdvd
  by_cases hb1 : (b : ZMod p) = 1
  · rw [hb1] at hdvd
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hdvd
    rw [ZMod.natCast_eq_zero_iff] at hdvd
    have := (Nat.prime_dvd_prime_iff_eq hp ht).mp hdvd
    omega
  · have hb0 : (b : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    have hgeom := mul_neg_geom_sum (b : ZMod p) t
    rw [hdvd, mul_zero, eq_comm, sub_eq_zero, eq_comm] at hgeom
    have hferm := ZMod.pow_card_sub_one_eq_one hb0
    have hcop : Nat.Coprime t (p - 1) := (Nat.Prime.coprime_iff_not_dvd ht).mpr fun hd =>
      absurd (Nat.le_of_dvd (by have := hp.two_le; omega) hd) (by omega)
    have := pow_gcd_eq_one.mpr ⟨hgeom, hferm⟩
    rw [Nat.Coprime.gcd_eq_one hcop, pow_one] at this
    exact hb1 this

-- For primes `p < t` and `b > 1` prime to `p`, the `p`-part of `b ^ t - 1` divides `b - 1`.
private theorem ordProj_dvd_sub_one {p b t : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ b) (hb : 1 < b)
    (ht : t.Prime) (hpt : p < t) : p ^ (b ^ t - 1).factorization p ∣ b - 1 := by
  have hS := not_dvd_geom_sum hp hpb ht hpt
  have hN : b ^ t - 1 = (b - 1) * ∑ i ∈ Finset.range t, b ^ i := by
    have h := geom_sum_mul (b : ℤ) t
    have h1 : 1 ≤ b ^ t := Nat.one_le_pow _ _ (by omega)
    zify [h1, (show 1 ≤ b by omega)]
    linarith
  have hb1 : b - 1 ≠ 0 := by omega
  have hS0 : ∑ i ∈ Finset.range t, b ^ i ≠ 0 := by
    intro h
    exact hS (h ▸ dvd_zero p)
  rw [hN, Nat.factorization_mul hb1 hS0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hS, add_zero]
  exact Nat.ordProj_dvd (b - 1) p

-- For primes `p ≠ q` and `i, j > 0`: if, for every `t`, every `m` prime to `p * q` that divides
-- `(q ^ j) ^ t - 1` also divides `(p ^ i) ^ t - 1`, then `q ^ j ≤ p ^ i`.
theorem le_of_forall_dvd_pow_sub_one {p q i j : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hi : 0 < i) (hj : 0 < j)
    (h : ∀ m t : ℕ, m.Coprime (p * q) → m ∣ (q ^ j) ^ t - 1 → m ∣ (p ^ i) ^ t - 1) :
    q ^ j ≤ p ^ i := by
  set a := p ^ i with ha
  set b := q ^ j with hb
  have ha1 : 1 < a := Nat.one_lt_pow hi.ne' hp.one_lt
  have hb1 : 1 < b := Nat.one_lt_pow hj.ne' hq.one_lt
  by_contra hlt
  push Not at hlt
  obtain ⟨t, hT, ht⟩ := Nat.exists_infinite_primes (p + a * b + b + 2)
  have hpt : p < t := by omega
  have hpb : ¬ p ∣ b := fun hd =>
    hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd))
  set N := b ^ t - 1 with hN
  have hN0 : N ≠ 0 := by
    have : 1 < b ^ t := Nat.one_lt_pow ht.ne_zero hb1
    omega
  set m := N / p ^ N.factorization p with hm
  have hmN : m ∣ N := Nat.ordCompl_dvd N p
  have hmp : m.Coprime p := (Nat.coprime_ordCompl hp hN0).symm
  have hNq : N.Coprime q := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq]
    intro hd
    have h1 : q ∣ b ^ t := dvd_pow (dvd_pow_self q hj.ne') ht.ne_zero
    have h2 : q ∣ b ^ t - N := Nat.dvd_sub h1 hd
    rw [hN, Nat.sub_sub_self (Nat.one_le_pow _ _ (by omega))] at h2
    exact hq.one_lt.ne' (Nat.dvd_one.mp h2)
  have hmq : m.Coprime q := hNq.coprime_dvd_left hmN
  have hma := h m t (Nat.Coprime.mul_right hmp hmq) hmN
  have hat : 0 < a ^ t - 1 := by
    have : 1 < a ^ t := Nat.one_lt_pow ht.ne_zero ha1
    omega
  have hmle : m ≤ a ^ t - 1 := Nat.le_of_dvd hat hma
  have hproj : p ^ N.factorization p ≤ b - 1 :=
    Nat.le_of_dvd (by omega) (ordProj_dvd_sub_one hp hpb hb1 ht hpt)
  have hNeq : N = m * p ^ N.factorization p := by
    rw [hm, mul_comm]
    exact (Nat.ordProj_mul_ordCompl_eq_self N p).symm
  have hNle : N ≤ (a ^ t - 1) * (b - 1) := hNeq ▸ Nat.mul_le_mul hmle hproj
  -- but `a ^ t * b < b ^ t`
  have hbig : a ^ t * b < b ^ t := by
    have h1 := pow_mul_lt_succ_pow (a := a) (t := t) (by omega)
    have h2 : (a + 1) ^ t ≤ b ^ t := Nat.pow_le_pow_left hlt t
    have h3 : a ^ t * b < a ^ (t - 1) * (a + t) := by
      rw [show t = t - 1 + 1 by omega, pow_succ, show t - 1 + 1 = t by omega]
      have : 0 < a ^ (t - 1) := pow_pos (by omega) _
      nlinarith
    omega
  have : (a ^ t - 1) * (b - 1) < a ^ t * b := by
    calc (a ^ t - 1) * (b - 1) ≤ a ^ t * (b - 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ < a ^ t * b := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  omega

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
