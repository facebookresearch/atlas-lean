/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LucasLehmer
public import MathlibExt.NumberTheory.LehmerCompanionMersenneDivisibility
public import MathlibExt.NumberTheory.LehmerCompanionMersennePrimality

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Lucas–Lehmer test with the rational seed `6/5`

Proves Theorem 17 of E. L. Roettger and H. C. Williams, *Some Remarks Concerning the Lucas-Lehmer
Primality Test*, Journal of Integer Sequences 28 (2025), Article 25.2.5.

The sequence is `s_{i+1} = s_i² - 2` computed modulo `M_n = 2ⁿ - 1`, so `s_{k}` is the
`(k - 1)`-fold iterate of `x ↦ x² - 2` from the seed `s_1`. The rational seed `6/5` is read in
`ZMod M_n` as `6 · 5⁻¹`; `5` is a unit modulo `M_n` for odd `n`, since `5 ∣ 2ⁿ - 1` only when
`4 ∣ n`.
-/

namespace MetaMathlibExt

@[expose] public section

namespace lucasLehmerSixDivFive

private abbrev GI (R : Type*) [CommRing R] := QuadraticAlgebra R (-1) 0

/-- In a commutative ring with `i ^ 2 = -1` adjoined, `2 + i` and `2 - i` have product `5`. -/
private lemma gi_mul_conj {R : Type*} [CommRing R] :
    (⟨2, 1⟩ : GI R) * ⟨2, -1⟩ = algebraMap R (GI R) 5 := by
  ext
  · change (2 : R) * 2 + -1 * 1 * -1 = 5
    norm_num
  · change (2 : R) * -1 + 1 * 2 + 0 * 1 * -1 = 0
    norm_num

/-- If `ε ^ 2 = 1`, the even powers of `z = 2 + ε * i` satisfy the recurrence
`z ^ (2 * (k + 2)) = 6 * z ^ (2 * (k + 1)) - 25 * z ^ (2 * k)`. -/
private lemma gi_even_pow_recurrence {R : Type*} [CommRing R] {ε : R} (hε : ε ^ 2 = 1) (k : ℕ) :
    (⟨2, ε⟩ : GI R) ^ (2 * (k + 2)) =
      6 * (⟨2, ε⟩ : GI R) ^ (2 * (k + 1)) - 25 * (⟨2, ε⟩ : GI R) ^ (2 * k) := by
  have hsq : (⟨2, ε⟩ : GI R) ^ 2 = ⟨3, 4 * ε⟩ := by
    ext <;> simp [sq]
    · linear_combination -hε
    · ring
  have hquad : (⟨3, 4 * ε⟩ : GI R) ^ 2 = 6 * ⟨3, 4 * ε⟩ - 25 := by
    ext <;> simp [sq, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
    · linear_combination -16 * hε
    · ring
  rw [← hsq] at hquad
  linear_combination (⟨2, ε⟩ : GI R) ^ (2 * k) * hquad

private lemma gi_pow_two_mul_add_conj {R : Type*} [CommRing R] (k : ℕ) :
    (⟨2, 1⟩ : GI R) ^ (2 * k) + (⟨2, -1⟩ : GI R) ^ (2 * k) =
      ⟨(lehmerV 16 5 (2 * k) : R), 0⟩ := by
  induction k using Nat.twoStepInduction with
  | zero =>
    ext <;> simp [lehmerV, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    ring
  | one =>
    ext <;> simp [lehmerV, sq]
    norm_num
  | more k ih0 ih1 =>
    rw [gi_even_pow_recurrence (one_pow 2), gi_even_pow_recurrence neg_one_sq,
      sub_add_sub_comm, ← mul_add, ← mul_add, ih1, ih0]
    have hrec : lehmerV 16 5 (2 * (k + 2)) =
        6 * lehmerV 16 5 (2 * (k + 1)) - 25 * lehmerV 16 5 (2 * k) := by
      have := lehmerV_add_four 16 5 (2 * k)
      norm_num at this
      simpa only [show 2 * (k + 2) = 2 * k + 4 by omega,
        show 2 * (k + 1) = 2 * k + 2 by omega] using this
    rw [hrec]
    ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]

/-- For `n ≥ 3`, the companion term at index `2 ^ (n - 2)` with parameters `16` and `5` is the sum
of the `2 ^ (n - 2)`-th powers of `2 + i` and `2 - i`. -/
private lemma gi_two_pow_add_conj {R : Type*} [CommRing R] {n : ℕ} (hn : 3 ≤ n) :
    (⟨2, 1⟩ : GI R) ^ (2 ^ (n - 2)) + (⟨2, -1⟩ : GI R) ^ (2 ^ (n - 2)) =
      ⟨(lehmerV 16 5 (2 ^ (n - 2)) : R), 0⟩ := by
  rw [show 2 ^ (n - 2) = 2 * 2 ^ (n - 3) by rw [← pow_succ']; congr 1; omega]
  exact gi_pow_two_mul_add_conj _

private lemma lehmerV_sixteen_five_double (k : ℕ) :
    lehmerV 16 5 (4 * k) = lehmerV 16 5 (2 * k) ^ 2 - 2 * 5 ^ (2 * k) := by
  have h1 := gi_pow_two_mul_add_conj (R := ℤ) (2 * k)
  have h2 := gi_pow_two_mul_add_conj (R := ℤ) k
  have halg : (⟨2, 1⟩ : GI ℤ) ^ (2 * (2 * k)) + (⟨2, -1⟩ : GI ℤ) ^ (2 * (2 * k)) =
      ((⟨2, 1⟩ : GI ℤ) ^ (2 * k) + (⟨2, -1⟩ : GI ℤ) ^ (2 * k)) ^ 2 -
        2 * ((⟨2, 1⟩ : GI ℤ) * ⟨2, -1⟩) ^ (2 * k) := by
    have e : ∀ x : GI ℤ, x ^ (2 * (2 * k)) = (x ^ (2 * k)) ^ 2 := fun x => by
      rw [← pow_mul]; congr 1; omega
    rw [e, e, mul_pow]
    ring
  rw [gi_mul_conj, ← map_pow, h2] at halg
  have hre := congrArg QuadraticAlgebra.re (h1.symm.trans halg)
  have h5 : (algebraMap ℤ (GI ℤ) (5 ^ (2 * k))).re = 5 ^ (2 * k) := rfl
  have h5i : (algebraMap ℤ (GI ℤ) (5 ^ (2 * k))).im = 0 := rfl
  simpa only [show 2 * (2 * k) = 4 * k by omega, sq, QuadraticAlgebra.re_sub,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
    h5, h5i, zero_mul, mul_zero, sub_zero, add_zero, Int.cast_id] using hre

private lemma mersenne_mod_five_of_mod_four {n : ℕ} :
    (n % 4 = 3 → mersenne n % 5 = 2) ∧ (n % 4 = 1 → mersenne n % 5 = 1) := by
  have hpow : 2 ^ n % 5 = 2 ^ (n % 4) % 5 := by
    conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    simp
  have hsucc := succ_mersenne n
  constructor <;> intro hn <;> norm_num [hn] at hpow <;> omega

private lemma coprime_mersenne_five {n : ℕ} (hodd : n % 4 = 3 ∨ n % 4 = 1) :
    Nat.Coprime (mersenne n) 5 := by
  have hmod := mersenne_mod_five_of_mod_four (n := n)
  exact (Nat.prime_five.coprime_iff_not_dvd.mpr (by omega)).symm

/-- For an odd natural number `m`, an integer `a` and a natural number `k`, the Jacobi symbols of
`a * (2 ^ k) ^ 2` and `a` at `m` are equal. -/
private lemma jacobiSym_mul_two_pow_sq {m : ℕ} (hm : Odd m) (a : ℤ) (k : ℕ) :
    jacobiSym (a * (2 ^ k) ^ 2) m = jacobiSym a m := by
  have hcop : Nat.Coprime (2 ^ k) m := (Nat.coprime_two_left.mpr hm).pow_left k
  rw [jacobiSym.mul_left, jacobiSym.sq_one' (by exact_mod_cast hcop), mul_one]

private lemma lehmerV_pow_eq_mul_iterate {m : ℕ} (h5 : Nat.Coprime m 5) (k : ℕ) :
    (lehmerV 16 5 (2 ^ (k + 1)) : ZMod m) =
      (5 : ZMod m) ^ (2 ^ k) * (fun x : ZMod m => x ^ 2 - 2)^[k] (6 * 5⁻¹) := by
  have hu5 : IsUnit (5 : ZMod m) := (ZMod.isUnit_iff_coprime 5 m).mpr h5.symm
  have hu : (5 : ZMod m) * 5⁻¹ = 1 := ZMod.mul_inv_of_unit 5 hu5
  induction k with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, Function.iterate_zero, id_eq]
    have h2 : lehmerV 16 5 2 = 6 := by decide
    rw [h2]
    push_cast
    calc (6 : ZMod m) = 6 * (5 * 5⁻¹) := by rw [hu, mul_one]
      _ = 5 * (6 * 5⁻¹) := by ring
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hdbl : lehmerV 16 5 (2 ^ (k + 1 + 1)) =
        lehmerV 16 5 (2 ^ (k + 1)) ^ 2 - 2 * 5 ^ (2 ^ (k + 1)) := by
      have := lehmerV_sixteen_five_double (2 ^ k)
      simpa only [show 4 * 2 ^ k = 2 ^ (k + 1 + 1) by ring,
        show 2 * 2 ^ k = 2 ^ (k + 1) by ring] using this
    rw [hdbl]
    push_cast
    rw [ih]
    have hpow : (5 : ZMod m) ^ (2 ^ (k + 1)) = ((5 : ZMod m) ^ (2 ^ k)) ^ 2 := by
      rw [← pow_mul]; congr 1
    rw [hpow]
    ring

private lemma dvd_lehmerV_iff_iterate_eq_zero {m : ℕ} (h5 : Nat.Coprime m 5) (k : ℕ) :
    (m : ℤ) ∣ lehmerV 16 5 (2 ^ (k + 1)) ↔
      (fun x : ZMod m => x ^ 2 - 2)^[k] (6 * 5⁻¹) = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, lehmerV_pow_eq_mul_iterate h5 k]
  have hu : IsUnit ((5 : ZMod m) ^ (2 ^ k)) :=
    IsUnit.pow _ ((ZMod.isUnit_iff_coprime 5 m).mpr h5.symm)
  exact hu.mul_right_eq_zero

private lemma gi_charP (p : ℕ) [Fact p.Prime] : CharP (GI (ZMod p)) p :=
  charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p

private lemma gi_pow_prime (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x y : ZMod p) :
    (⟨x, y⟩ : GI (ZMod p)) ^ p =
      if p % 4 = 1 then ⟨x, y⟩ else ⟨x, -y⟩ := by
  have : CharP (GI (ZMod p)) p := gi_charP p
  have hdecomp : (⟨x, y⟩ : GI (ZMod p)) =
      algebraMap (ZMod p) (GI (ZMod p)) x +
        algebraMap (ZMod p) (GI (ZMod p)) y * QuadraticAlgebra.omega := by
    ext <;> simp
  have hω2 : (QuadraticAlgebra.omega : GI (ZMod p)) ^ 2 = -1 := by
    ext <;> simp [sq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
  have hωp : (QuadraticAlgebra.omega : GI (ZMod p)) ^ p =
      (-1 : GI (ZMod p)) ^ (p / 2) * QuadraticAlgebra.omega := by
    calc (QuadraticAlgebra.omega : GI (ZMod p)) ^ p
        = QuadraticAlgebra.omega ^ (2 * (p / 2) + 1) := by congr 1; omega
      _ = (QuadraticAlgebra.omega ^ 2) ^ (p / 2) * QuadraticAlgebra.omega := by
          rw [pow_add, pow_mul, pow_one]
      _ = (-1 : GI (ZMod p)) ^ (p / 2) * QuadraticAlgebra.omega := by rw [hω2]
  rw [hdecomp, add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card, hωp]
  split_ifs with h4
  · have heven : Even (p / 2) := ⟨p / 4, by omega⟩
    rw [heven.neg_one_pow, one_mul]
  · have hodd : Odd (p / 2) := ⟨p / 4, by omega⟩
    rw [hodd.neg_one_pow]
    ext <;> simp

private lemma mersenne_prime_of_dvd_lehmerV_half {n : ℕ} (h5 : 5 ≤ n)
    (hcop5 : Nat.Coprime (mersenne n) 5)
    (hV : (mersenne n : ℤ) ∣ lehmerV 16 5 (2 ^ (n - 2))) :
    (mersenne n).Prime := by
  by_contra hnp
  let m := mersenne n
  have hm1 : 1 < m := one_lt_mersenne.mpr (by omega)
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime hm1.ne'
  have : Fact p.Prime := ⟨hp⟩
  have hpd : p ∣ m := Nat.minFac_dvd m
  have hpsq : p * p ≤ m := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hp2 : p ≠ 2 := by
    intro h2
    have h2m : 2 ∣ m := h2 ▸ hpd
    have hm4 : m % 4 = 3 := mersenne_mod_four (by omega)
    omega
  have hp5 : p ≠ 5 := by
    intro h5eq
    exact Nat.prime_five.coprime_iff_not_dvd.mp hcop5.symm (h5eq ▸ hpd)
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h5_ne : (5 : ZMod p) ≠ 0 := mod_cast ZMod.prime_ne_zero p 5 hp5
  let α : GI (ZMod p) := ⟨2, 1⟩
  let β : GI (ZMod p) := ⟨2, -1⟩
  have hαβ : α * β = algebraMap (ZMod p) (GI (ZMod p)) 5 := gi_mul_conj
  have h5inv : algebraMap (ZMod p) (GI (ZMod p)) 5 *
      algebraMap (ZMod p) (GI (ZMod p)) (5 : ZMod p)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ h5_ne, map_one]
  let u : (GI (ZMod p))ˣ := Units.mkOfMulEqOne
    (α ^ 2 * algebraMap (ZMod p) (GI (ZMod p)) (5 : ZMod p)⁻¹)
    (β ^ 2 * algebraMap (ZMod p) (GI (ZMod p)) (5 : ZMod p)⁻¹) (by
      calc _ = (α * β * algebraMap (ZMod p) (GI (ZMod p)) (5 : ZMod p)⁻¹) ^ 2 := by ring
        _ = 1 := by rw [hαβ, h5inv, one_pow])
  have hsum0 : α ^ (2 ^ (n - 2)) + β ^ (2 ^ (n - 2)) = 0 := by
    have hzero : (lehmerV 16 5 (2 ^ (n - 2)) : ZMod p) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact (Int.natCast_dvd_natCast.mpr hpd).trans hV
    rw [gi_two_pow_add_conj (by omega), hzero]
    rfl
  have hu_pow_neg : u ^ (2 ^ (n - 2)) = -1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    change (α ^ 2 * algebraMap (ZMod p) (GI (ZMod p)) (5 : ZMod p)⁻¹) ^ (2 ^ (n - 2)) = -1
    rw [sq, mul_assoc, mul_pow, eq_neg_of_add_eq_zero_left hsum0, neg_mul, ← mul_pow,
      ← mul_assoc, mul_comm β α, hαβ, h5inv, one_pow]
  have hneg_ne_one : (-1 : (GI (ZMod p))ˣ) ≠ 1 := by
    intro h
    have hre := congrArg (fun x : (GI (ZMod p))ˣ => (x : GI (ZMod p)).re) h
    simp only [Units.val_neg, Units.val_one, QuadraticAlgebra.re_neg,
      QuadraticAlgebra.re_one] at hre
    exact ZMod.prime_ne_zero p 2 hp2 (by push_cast; linear_combination -hre)
  have hord : orderOf u = 2 ^ (n - 1) := by
    have hpow1 : u ^ (2 ^ (n - 1)) = 1 := by
      rw [show 2 ^ (n - 1) = 2 ^ (n - 2) * 2 by rw [← pow_succ]; congr 1; omega,
        pow_mul, hu_pow_neg]
      norm_num
    have hnot : u ^ (2 ^ (n - 2)) ≠ 1 := by rw [hu_pow_neg]; exact hneg_ne_one
    rw [show n - 1 = (n - 2) + 1 by omega] at hpow1 ⊢
    exact orderOf_eq_prime_pow hnot hpow1
  have hge : 2 ^ (n - 1) - 1 ≤ p := by
    have hαp : α ^ p = if p % 4 = 1 then α else β := gi_pow_prime p hp2 2 1
    have h5p : algebraMap (ZMod p) (GI (ZMod p)) (5 : ZMod p)⁻¹ ^ p =
        algebraMap (ZMod p) (GI (ZMod p)) (5 : ZMod p)⁻¹ := by
      rw [← map_pow, ZMod.pow_card]
    have hup : u ^ p = if p % 4 = 1 then u else u⁻¹ := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val]
      change (α ^ 2 * algebraMap (ZMod p) (GI (ZMod p)) (5 : ZMod p)⁻¹) ^ p = _
      rw [mul_pow, ← pow_mul, mul_comm 2 p, pow_mul, hαp, h5p]
      split_ifs <;> rfl
    have hp1 := hp.one_lt
    split_ifs at hup
    · have hu1 : u ^ (p - 1) = 1 := by
        apply mul_right_cancel (b := u)
        rw [← pow_succ, Nat.sub_add_cancel hp1.le, hup, one_mul]
      have hle := orderOf_le_of_pow_eq_one (by omega) hu1
      omega
    · have hu1 : u ^ (p + 1) = 1 := by rw [pow_succ, hup, inv_mul_cancel]
      have hle := orderOf_le_of_pow_eq_one p.succ_pos hu1
      omega
  have hpow_ge : 2 ^ 4 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm_eq : m + 1 = 2 * 2 ^ (n - 1) := by
    rw [succ_mersenne, ← pow_succ']; congr 1; omega
  have hp15 : 15 ≤ p := by omega
  have hpp : p * p ≤ 2 * p + 1 := by omega
  nlinarith

private lemma dvd_lehmerV_half_of_prime {n : ℕ} (h5 : 5 ≤ n) (hn4 : n % 4 = 1)
    (hp : (mersenne n).Prime) :
    (mersenne n : ℤ) ∣ lehmerV 16 5 (2 ^ (n - 2)) := by
  let p := mersenne n
  have : Fact p.Prime := ⟨hp⟩
  have hp4 : p % 4 = 3 := mersenne_mod_four (by omega)
  have hp5 : p % 5 = 1 := (mersenne_mod_five_of_mod_four (n := n)).2 hn4
  have hp2 : p ≠ 2 := by omega
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h5_ne : (5 : ZMod p) ≠ 0 := mod_cast ZMod.prime_ne_zero p 5 (by omega)
  have h2_ne : (2 : ZMod p) ≠ 0 := mod_cast ZMod.prime_ne_zero p 2 hp2
  -- Find an element `ζ ∈ (ZMod p)ˣ` of order `5` via Cauchy's theorem.
  have h5dvd : 5 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    omega
  obtain ⟨ζu, hζu⟩ := exists_prime_orderOf_dvd_card 5 h5dvd
  let ζ : ZMod p := ζu
  have hζ : IsPrimitiveRoot ζ 5 :=
    IsPrimitiveRoot.coe_units_iff.mpr (hζu ▸ IsPrimitiveRoot.orderOf ζu)
  have hζ5 : ζ ^ 5 = 1 := hζ.pow_eq_one
  have hζsum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
    simpa [Finset.sum_range_succ] using hζ.geom_sum_eq_zero (by norm_num)
  have hζ6 : ζ ^ 6 = ζ := by rw [pow_succ, hζ5, one_mul]
  have hζ7 : ζ ^ 7 = ζ ^ 2 := by rw [show (7 : ℕ) = 5 + 2 by rfl, pow_add, hζ5, one_mul]
  have hζ8 : ζ ^ 8 = ζ ^ 3 := by rw [show (8 : ℕ) = 5 + 3 by rfl, pow_add, hζ5, one_mul]
  let a : ZMod p := ζ - ζ ^ 2 - ζ ^ 3 + ζ ^ 4
  have ha2 : a ^ 2 = 5 := by
    calc a ^ 2 = ζ ^ 2 - 2 * ζ ^ 3 - ζ ^ 4 + 4 * ζ ^ 5 - ζ ^ 6 - 2 * ζ ^ 7 + ζ ^ 8 := by
          dsimp [a]; ring
      _ = 4 - (ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) := by rw [hζ5, hζ6, hζ7, hζ8]; ring
      _ = 5 := by linear_combination -hζsum
  have ha_ne : a ≠ 0 := fun h => h5_ne (by rw [← ha2, h]; ring)
  have h2a_ne : 2 + a ≠ 0 := by
    intro h
    have h1 : (2 + a) * (2 - a) = -1 := by linear_combination -ha2
    rw [h, zero_mul] at h1
    have h01 : (1 : ZMod p) = 0 := by linear_combination h1
    exact one_ne_zero h01
  -- `-(5 + 2a)` is a nonzero square in `ZMod p`.
  let t : ZMod p := (1 + a) * (2 : ZMod p)⁻¹ * (ζ - ζ ^ 4)
  have ht2 : t ^ 2 = -(5 + 2 * a) := by
    have h2ζ : 2 * (ζ - ζ ^ 4) ^ 2 = -(5 + a) := by
      calc 2 * (ζ - ζ ^ 4) ^ 2 = 2 * ζ ^ 2 - 4 * ζ ^ 5 + 2 * ζ ^ 8 := by ring
        _ = 2 * ζ ^ 2 + 2 * ζ ^ 3 - 4 := by rw [hζ5, hζ8]; ring
        _ = -(5 + a) := by dsimp [a]; linear_combination hζsum
    have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2_ne
    apply mul_left_cancel₀ (pow_ne_zero 3 h2_ne)
    calc (2 : ZMod p) ^ 3 * t ^ 2
        = (1 + a) ^ 2 * (2 * (ζ - ζ ^ 4) ^ 2) * (2 * (2 : ZMod p)⁻¹) ^ 2 := by
          dsimp [t]; ring
      _ = (1 + a) ^ 2 * (-(5 + a)) := by rw [h2ζ, h2inv, one_pow, mul_one]
      _ = (2 : ZMod p) ^ 3 * -(5 + 2 * a) := by linear_combination -(a + 7) * ha2
  have ht_ne : t ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num)] at ht2
    have h52 : 5 + 2 * a = 0 := by linear_combination ht2
    have hprod : 5 + 2 * a = a * (2 + a) := by linear_combination -ha2
    rw [hprod] at h52
    exact (mul_ne_zero ha_ne h2a_ne) h52
  -- Evaluate `(2 * (5 + 2a))^((p - 1) / 2) = -1` in `ZMod p`.
  have h2pow_half : (2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
    have h := legendreSym.eq_pow p 2
    rw [legendreSym_mersenne_two (by omega), show p / 2 = (p - 1) / 2 by omega] at h
    exact_mod_cast h.symm
  have h52a_half : (5 + 2 * a) ^ ((p - 1) / 2) = -1 := by
    have hneg : (-(5 + 2 * a)) ^ ((p - 1) / 2) = 1 := by
      rw [← ht2, ← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one ht_ne
    have hodd : Odd ((p - 1) / 2) := ⟨p / 4, by omega⟩
    rw [neg_eq_neg_one_mul, mul_pow, hodd.neg_one_pow] at hneg
    linear_combination -hneg
  have hcoeff_half : (2 * (5 + 2 * a)) ^ ((p - 1) / 2) = -1 := by
    rw [mul_pow, h2pow_half, h52a_half, one_mul]
  -- Compute `w^(p + 1)` in `GI (ZMod p)` two ways, where `w = (2 + a) + i`.
  let φ := algebraMap (ZMod p) (GI (ZMod p))
  let α : GI (ZMod p) := ⟨2, 1⟩
  let β : GI (ZMod p) := ⟨2, -1⟩
  let w : GI (ZMod p) := ⟨2 + a, 1⟩
  have hw2 : w ^ 2 = φ (2 * (2 + a)) * α := by
    ext <;> simp [w, α, φ, sq]
    · linear_combination ha2
    · ring
  have hwp : w ^ p = ⟨2 + a, -1⟩ := by
    have := gi_pow_prime p hp2 (2 + a) 1
    simpa [w, show ¬ p % 4 = 1 by omega] using this
  have hwp1_lhs : w ^ (p + 1) = φ (2 * (2 + a) * a) := by
    rw [pow_succ, hwp]
    ext
    · change (2 + a) * (2 + a) + -1 * (-1) * 1 = 2 * (2 + a) * a
      linear_combination -ha2
    · change (2 + a) * 1 + (-1) * (2 + a) + 0 * (-1) * 1 = 0
      ring
  have hp1_eq : p + 1 = 2 ^ n := succ_mersenne n
  have hpow_half : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
  have hwp1_rhs : w ^ (p + 1) =
      φ ((2 * (2 + a)) ^ (2 ^ (n - 1))) * α ^ (2 ^ (n - 1)) := by
    rw [hp1_eq, show 2 ^ n = 2 * 2 ^ (n - 1) by
      rw [← pow_succ']; congr 1; omega, pow_mul, hw2, mul_pow, map_pow]
  have hpow_split : (p - 1) / 2 + 1 = 2 ^ (n - 1) := by
    have : 2 * 2 ^ (n - 1) = 2 ^ n := by rw [← pow_succ']; congr 1; omega
    omega
  have hcancel : φ a =
      φ ((2 * (2 + a)) ^ ((p - 1) / 2)) * α ^ (2 ^ (n - 1)) := by
    apply ((IsUnit.mk0 _ (mul_ne_zero h2_ne h2a_ne)).map φ).mul_left_cancel
    rw [← mul_assoc, ← map_mul, ← map_mul, ← pow_succ', hpow_split, ← hwp1_rhs, hwp1_lhs]
  have hkey : φ ((5 : ZMod p) ^ (2 ^ (n - 2))) = - α ^ (2 ^ (n - 1)) := by
    have hmul := congrArg (φ (a ^ ((p - 1) / 2)) * ·) hcancel
    simp only [← mul_assoc, ← map_mul] at hmul
    have hlhs : a ^ ((p - 1) / 2) * a = (5 : ZMod p) ^ (2 ^ (n - 2)) := by
      rw [← pow_succ, hpow_split, hpow_half, pow_mul, ha2]
    have hrhs : a ^ ((p - 1) / 2) * (2 * (2 + a)) ^ ((p - 1) / 2) = -1 := by
      rw [← mul_pow]
      have : a * (2 * (2 + a)) = 2 * (5 + 2 * a) := by linear_combination 2 * ha2
      rw [this, hcoeff_half]
    rw [hlhs, hrhs, map_neg, map_one, neg_one_mul] at hmul
    exact hmul
  -- Multiply by `β^(2^(n-2))` and cancel `5^(2^(n-2))`.
  have hαβ : α * β = φ 5 := gi_mul_conj
  have hsum0 : α ^ (2 ^ (n - 2)) + β ^ (2 ^ (n - 2)) = 0 := by
    have hmul := congrArg (· * β ^ (2 ^ (n - 2))) hkey
    have hα_split : α ^ (2 ^ (n - 1)) * β ^ (2 ^ (n - 2)) =
        α ^ (2 ^ (n - 2)) * φ ((5 : ZMod p) ^ (2 ^ (n - 2))) := by
      rw [hpow_half, two_mul, pow_add, mul_assoc, ← mul_pow, hαβ, map_pow]
    rw [neg_mul, hα_split] at hmul
    have hfact : φ ((5 : ZMod p) ^ (2 ^ (n - 2))) *
        (α ^ (2 ^ (n - 2)) + β ^ (2 ^ (n - 2))) = 0 := by
      linear_combination hmul
    exact ((IsUnit.mk0 _ (pow_ne_zero _ h5_ne)).map φ).mul_right_eq_zero.mp hfact
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hre := congrArg QuadraticAlgebra.re ((gi_two_pow_add_conj (by omega)).symm.trans hsum0)
  simpa using hre

end lucasLehmerSixDivFive

/-- **Lucas–Lehmer test with the rational seed $6/5$.** Let $n \ge 3$, let $M_n = 2^n - 1$, and
define $s_1 = 6 \cdot 5^{-1}$ and $s_{k+1} = s_k^2 - 2$ in $\mathbb{Z}/M_n\mathbb{Z}$. If
$n \equiv 3 \pmod 4$, then $M_n$ is prime if and only if $s_{n-1} = 0$. If $n \equiv 1 \pmod 4$,
then $M_n$ is prime if and only if $s_{n-2} = 0$.

In both cases $n$ is odd, so $5$ does not divide $M_n$ and $5^{-1}$ is the inverse of $5$
modulo $M_n$.

Source: E. L. Roettger and H. C. Williams, *Some Remarks Concerning the Lucas-Lehmer Primality
Test*, Journal of Integer Sequences 28 (2025), Article 25.2.5, Theorem 17. -/
theorem mersenne_prime_iff_lucasLehmer_six_div_five {n : ℕ} (h3 : 3 ≤ n) :
    (n % 4 = 3 → ((mersenne n).Prime ↔
      (fun x : ZMod (mersenne n) => x ^ 2 - 2)^[n - 2] (6 * 5⁻¹) = 0)) ∧
    (n % 4 = 1 → ((mersenne n).Prime ↔
      (fun x : ZMod (mersenne n) => x ^ 2 - 2)^[n - 3] (6 * 5⁻¹) = 0)) := by
  constructor
  · intro hn4
    have hodd : Odd n := ⟨n / 2, by omega⟩
    have hcop5 : Nat.Coprime (mersenne n) 5 :=
      lucasLehmerSixDivFive.coprime_mersenne_five (Or.inl hn4)
    have hiff := lucasLehmerSixDivFive.dvd_lehmerV_iff_iterate_eq_zero hcop5 (n - 2)
    rw [show n - 2 + 1 = n - 1 by omega] at hiff
    rw [← hiff]
    constructor
    · intro hp
      have hm4 : mersenne n % 4 = 3 := mersenne_mod_four (by omega)
      have hm5 : mersenne n % 5 = 2 :=
        (lucasLehmerSixDivFive.mersenne_mod_five_of_mod_four (n := n)).1 hn4
      have hm_odd : Odd (mersenne n) := mersenne_odd.mpr (by omega)
      have hDR : jacobiSym ((16 - 4 * 5) * 16) (mersenne n) = -1 := by
        rw [show ((16 - 4 * 5) * 16 : ℤ) = -1 * (2 ^ 3) ^ 2 by norm_num,
          lucasLehmerSixDivFive.jacobiSym_mul_two_pow_sq hm_odd, jacobiSym.at_neg_one hm_odd,
          ZMod.χ₄_nat_three_mod_four hm4]
      have hQR : jacobiSym (5 * 16) (mersenne n) = -1 := by
        rw [show (5 * 16 : ℤ) = ((5 : ℕ) : ℤ) * (2 ^ 2) ^ 2 by norm_num,
          lucasLehmerSixDivFive.jacobiSym_mul_two_pow_sq hm_odd,
          jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num : 5 % 4 = 1) hm_odd,
          jacobiSym.mod_left]
        norm_cast
        rw [hm5, show ((2 : ℕ) : ℤ) = 2 by rfl, jacobiSym.at_two (by decide : Odd 5)]
        decide
      exact mersenne_dvd_lehmerV_of_jacobi hodd h3 hp 16 5 hDR hQR
    · intro hV
      exact mersenne_prime_of_dvd_lehmerV hodd h3 16 5 (by exact_mod_cast hcop5) hV
  · intro hn4
    have h5 : 5 ≤ n := by omega
    have hcop5 : Nat.Coprime (mersenne n) 5 :=
      lucasLehmerSixDivFive.coprime_mersenne_five (Or.inr hn4)
    have hiff := lucasLehmerSixDivFive.dvd_lehmerV_iff_iterate_eq_zero hcop5 (n - 3)
    rw [show n - 3 + 1 = n - 2 by omega] at hiff
    rw [← hiff]
    exact ⟨lucasLehmerSixDivFive.dvd_lehmerV_half_of_prime h5 hn4,
      lucasLehmerSixDivFive.mersenne_prime_of_dvd_lehmerV_half h5 hcop5⟩

/-! ### Lehmer sequences and the general test -/

/-- **Lehmer's companion sequence for $R = 2$ and $Q = -1$.** For $R = 2$ and $Q = -1$, Lehmer's
companion sequence has $\bar V_2(2, -1) = 4$, $\bar V_4(2, -1) = 14$ and
$\bar V_8(2, -1) = 194$.

These are the parameters giving the seed $4$, and $14 = 4^2 - 2$ and $194 = 14^2 - 2$, as the
doubling formula (LehmerV2n) predicts.

Source: E. L. Roettger and H. C. Williams, *Some Remarks Concerning the Lucas-Lehmer Primality
Test*, Journal of Integer Sequences 28 (2025), Article 25.2.5, Section 2 (formula (LehmerV2n) and
the case `R = 2`, `Q = -1` after Theorem 6). -/
theorem lehmerV_two_neg_one :
    lehmerV 2 (-1) 2 = 4 ∧ lehmerV 2 (-1) 4 = 14 ∧ lehmerV 2 (-1) 8 = 194 := by
  decide

end

end MetaMathlibExt
