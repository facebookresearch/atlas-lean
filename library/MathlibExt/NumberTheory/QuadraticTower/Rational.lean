/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticTower.Maximal

/-!
# Rational primes as square classes and as finite places
-/

@[expose] public noncomputable section

namespace NumberField.QuadraticTower.Internal

open Module IsDedekindDomain Finset
open scoped Pointwise

def rationalPrime (p : ℕ) (hp : p.Prime) : PrimeAt ℚ where
  asIdeal := Ideal.span {(p : 𝓞 ℚ)}
  isPrime := Ideal.isPrime_span_singleton_of_prime
    ((MulEquiv.prime_iff Rat.ringOfIntegersEquiv).mp
      (by rw [map_natCast]; exact Nat.prime_iff_prime_int.mp hp))
  ne_bot := by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero

private theorem rat_abs (p : ℕ) (hp : p.Prime) : Ideal.absNorm
    (rationalPrime p hp).asIdeal = p := by
  change Ideal.absNorm (Ideal.span {(p : 𝓞 ℚ)}) = p
  rw [Ideal.absNorm_span_singleton, show (p : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) (p : ℤ) by simp,
    Algebra.norm_algebraMap, RingOfIntegers.rank]
  simp

def rad (p : ℕ) : ℚˣ := if h : p ≠ 0 then _root_.Units.mk0 p (by exact_mod_cast h) else 1

private theorem rad_val {p : ℕ} (hp : p.Prime) : (rad p : ℚ) = p := by
  rw [rad, dite_eq_left hp.ne_zero]; rfl

theorem rad_pos {p : ℕ} (hp : p.Prime) : rad p ∈ PosAll ℚ := by
  intro φ
  rw [rad_val hp, map_natCast]
  exact_mod_cast hp.pos

open Classical in
theorem ord_rad (v : PrimeAt ℚ) {p : ℕ} (hp : p.Prime) :
    ord v (rad p) = if v = rationalPrime p hp then 1 else 0 := by
  have hn : (p : 𝓞 ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [ord, rad_val hp, ← map_natCast (algebraMap (𝓞 ℚ) ℚ) p,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hn,
    WithZero.log_exp, neg_neg]
  change ((multiplicity v.asIdeal (rationalPrime p hp).asIdeal : ℕ) : ℤ) = _
  rw [mult_primeAt]
  split <;> rfl

theorem ord_rat_rad {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ord (rationalPrime p hp) (rad q) = if p = q then 1 else 0 := by
  classical
  have hh : rationalPrime p hp = rationalPrime q hq ↔ p = q := by
    refine ⟨fun h => ?_, by rintro rfl; rfl⟩
    rw [← rat_abs p hp, h, rat_abs]
  rw [ord_rad _ hq]
  simp only [hh]

theorem rat_dyadic (v : PrimeAt ℚ) : Dyadic v ↔ v = rationalPrime 2 Nat.prime_two := by
  classical
  have hv := val_ord v (rad 2)
  rw [ord_rad v Nat.prime_two, rad_val Nat.prime_two, Nat.cast_ofNat] at hv
  unfold Dyadic
  rw [hv]
  split_ifs with he
  · rw [← WithZero.exp_zero (M := ℤ), WithZero.exp_lt_exp]
    exact iff_of_true (by norm_num) he
  · simp [he]

theorem rat_dyadicSplit : DyadicSplit ℚ := by
  intro v hv
  obtain rfl := (rat_dyadic v).mp hv
  refine ⟨?_, rat_abs _ _⟩
  have hh := val_ord (rationalPrime 2 Nat.prime_two) (rad 2)
  rw [ord_rat_rad Nat.prime_two Nat.prime_two, rad_val Nat.prime_two] at hh
  simpa using hh

theorem rad_loc_dyadic {p : ℕ} (hp : p.Prime) (hm : p % 8 = 1) :
    rad p ∈ locSq (rationalPrime 2 Nat.prime_two) := by
  let v := rationalPrime 2 Nat.prime_two
  have hv := (rat_dyadic v).mpr rfl
  have hd : (8 : 𝓞 ℚ) ∣ (p : 𝓞 ℚ) - 1 := by
    have h : (1 : ℕ) ≡ p [MOD 8] := hm.symm
    simpa using map_dvd (algebraMap ℤ (𝓞 ℚ)) h.dvd
  obtain ⟨b, hb⟩ := hd
  have he : (rad p : ℚ) - 1 = 2 ^ 3 * algebraMap (𝓞 ℚ) ℚ b := by
    rw [rad_val hp]
    simpa only [map_sub, map_one, map_mul, map_natCast, map_ofNat,
      show (2 : ℚ) ^ 3 = 8 by norm_num] using congrArg (algebraMap (𝓞 ℚ) ℚ) hb
  apply (show principal v ≤ locSq v from le_sup_right)
  change Ev v ((rad p : ℚ) - 1) < Ev v 2 ^ 2
  rw [he, map_mul, map_pow]
  exact (mul_le_of_le_one_right' (v.valuation_le_one _)).trans_lt
    (by rw [pow_succ]; exact mul_lt_of_lt_one_right (pow_pos (two_pos v) 2) hv)

theorem rad_loc_odd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq4 : q % 4 = 1)
    (hp8 : p % 8 = 1) (hqp : q ≡ 1 [MOD p]) : rad p ∈ locSq (rationalPrime q hq) := by
  let v := rationalPrime q hq
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have hn : q ≠ p := by
    rintro rfl
    have h : q % q = 1 % q := hqp
    rw [Nat.mod_self, Nat.one_mod_eq_one.mpr hq.ne_one] at h
    omega
  have hv : ¬Dyadic v := by
    intro h
    have hh := congrArg (fun w : PrimeAt ℚ => Ideal.absNorm w.asIdeal) ((rat_dyadic v).mp h)
    dsimp only [v] at hh
    rw [rat_abs, rat_abs] at hh
    exact hq2 hh
  have hu : Ev v (rad p : ℚ) = 1 :=
      (ord_zero_iff v _).mp (by rw [ord_rat_rad hq hp, ite_eq_right hn])
  rw [red_sq_iff v hv hu]
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hs : IsSquare (p : ZMod q) := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hq4 hp2).mpr
    (by rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hqp, Nat.cast_one]; exact ⟨1, (one_mul _).symm⟩)
  obtain ⟨x, hx⟩ := hs
  have hh : p ≡ x.val * x.val [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
    (by rw [Nat.cast_mul, ZMod.natCast_zmod_val, hx])
  have hd : (q : 𝓞 ℚ) ∣ (x.val : 𝓞 ℚ) * x.val - p := by
    simpa using map_dvd (algebraMap ℤ (𝓞 ℚ)) hh.dvd
  have hr : red v (rad p : ℚ) = Ideal.Quotient.mk v.asIdeal (p : 𝓞 ℚ) := by
    rw [← red_int, rad_val hp]
    change red v (p : ℚ) = red v (algebraMap (𝓞 ℚ) ℚ p)
    rw [map_natCast]
  rw [hr]
  refine ⟨Ideal.Quotient.mk v.asIdeal x.val, ?_⟩
  rw [← map_mul, eq_comm, Ideal.Quotient.eq]
  exact Ideal.mem_span_singleton.mpr hd

variable {S : Finset ℕ}

def radProd (S : Finset ℕ) : ℚˣ := ∏ p ∈ S, rad p

theorem radProd_val (hS : ∀ p ∈ S, p.Prime) : (radProd S : ℚ) = ((∏ p ∈ S, p : ℕ) : ℚ) := by
  change _root_.Units.coeHom ℚ (∏ p ∈ S, rad p) = _
  rw [map_prod, Nat.cast_prod]
  exact prod_congr rfl fun p hp => rad_val (hS _ hp)

theorem ord_rat_radProd {p : ℕ} (hp : p.Prime) (hS : ∀ q ∈ S, q.Prime) :
    ord (rationalPrime p hp) (radProd S) = if p ∈ S then 1 else 0 := by
  rw [radProd, ord_prod, sum_congr rfl (fun q hq => ord_rat_rad hp (hS q hq)), sum_ite_eq]

theorem radProd_nsq (hS : ∀ q ∈ S, q.Prime) (hne : S.Nonempty) : radProd S ∉ squares ⊤ := by
  obtain ⟨p, hp⟩ := hne
  intro h
  obtain ⟨x, _, hx⟩ := mem_squares.mp h
  have he := congrArg (ord (rationalPrime p (hS p hp))) hx
  rw [ord_pow, ord_rat_radProd _ hS, ite_eq_left hp] at he
  omega

end NumberField.QuadraticTower.Internal
