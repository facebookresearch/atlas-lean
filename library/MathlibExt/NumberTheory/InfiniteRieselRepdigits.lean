/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SierpinskiRieselRepdigits
import MathlibExt.NumberTheory.RepintegerCongruences
import Mathlib.FieldTheory.Finite.Basic

/-!
# Infinitely many Riesel repdigits in every base $b > 509203$

For every base $b > 509203$, the repdigits with digit $509203$ whose lengths are
congruent to $1$ modulo $2684354400$ are all congruent to $509203$ modulo
$11184810$, and hence are Riesel numbers by the covering system with moduli
$2, 3, 4, 8, 12, 24$ and primes $3, 7, 5, 17, 13, 241$. This gives infinitely many
Riesel repdigits in every such base.
-/

namespace MetaMathlibExt

namespace infinite_riesel_repdigits

-- A number congruent to $509203$ modulo $11184810$ is a Riesel number: one
-- of the six covering primes divides $N \cdot 2^n - 1$ for every $n \ge 1$, and
-- it is a proper divisor.
private theorem riesel_of_modEq {N : ℕ} (hN : N ≡ 509203 [MOD 11184810]) :
    IsRieselNumber N := by
  refine ⟨Nat.odd_iff.mpr (hN.of_dvd (by decide : 2 ∣ 11184810)), ?_⟩
  intro n hn
  have hcover : ∀ r : Fin 24, ∃ p ∈ [3, 7, 5, 17, 13, 241],
      2 ≤ p ∧ p ≤ 241 ∧ p ∣ 11184810 ∧ 2 ^ 24 ≡ 1 [MOD p] ∧
      509203 * 2 ^ (r : ℕ) ≡ 1 [MOD p] := by decide
  obtain ⟨p, _, hp, hple, hmod, hperiod, hr⟩ := hcover ⟨n % 24, Nat.mod_lt _ (by decide)⟩
  have hpow : 2 ^ n ≡ 2 ^ (n % 24) [MOD p] := by
    conv_lhs => rw [← Nat.mod_add_div n 24, pow_add, pow_mul]
    simpa only [one_pow, mul_one] using (hperiod.pow (n / 24)).mul_left (2 ^ (n % 24))
  have hfactor : p ∣ N * 2 ^ n - 1 :=
    (((hN.of_dvd hmod).mul hpow).trans hr).symm.dvd'
  have hN_le : 509203 ≤ N := calc
    509203 = N % 11184810 := hN.symm
    _ ≤ N := Nat.mod_le _ _
  have h2n : 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hn
  have hprod : 509203 * 2 ≤ N * 2 ^ n := Nat.mul_le_mul hN_le h2n
  exact Nat.not_prime_of_dvd_of_lt hfactor hp (by omega)

-- A repdigit with digit $509203$ whose length is $1$ modulo $2684354400 =
-- 11184810 \cdot 240$ is congruent to $509203$ modulo $11184810$: the period is
-- divisible by every covering prime and by one less than every covering prime.
private theorem repstring_modEq_11184810 {b t : ℕ} (hb : 509203 < b) (ht : 1 ≤ t)
    (htL : 2684354400 ∣ t - 1) :
    repstring b 509203 0 t ≡ 509203 [MOD 11184810] := by
  have hB : 2 ≤ b ^ (Nat.digits b 509203).length := by
    rw [Nat.digits_of_lt b 509203 (by decide) hb, List.length_singleton, pow_one]
    omega
  have h2 := repinteger_modEq (p := 2) (by decide) hB ht
    (dvd_trans (by decide) htL) (dvd_trans (by decide) htL)
  have h3 := repinteger_modEq (p := 3) (by decide) hB ht
    (dvd_trans (by decide) htL) (dvd_trans (by decide) htL)
  have h5 := repinteger_modEq (p := 5) (by decide) hB ht
    (dvd_trans (by decide) htL) (dvd_trans (by decide) htL)
  have h7 := repinteger_modEq (p := 7) (by decide) hB ht
    (dvd_trans (by decide) htL) (dvd_trans (by decide) htL)
  have h13 := repinteger_modEq (p := 13) (by decide) hB ht
    (dvd_trans (by decide) htL) (dvd_trans (by decide) htL)
  have h17 := repinteger_modEq (p := 17) (by decide) hB ht
    (dvd_trans (by decide) htL) (dvd_trans (by decide) htL)
  have h241 := repinteger_modEq (p := 241) (by decide +kernel) hB ht
    (dvd_trans (by norm_num) htL) (dvd_trans (by norm_num) htL)
  have h23 := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 3)).mp ⟨h2, h3⟩
  have h235 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (2 * 3) 5)).mp ⟨h23, h5⟩
  have h2357 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (2 * 3 * 5) 7)).mp ⟨h235, h7⟩
  have h235713 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (2 * 3 * 5 * 7) 13)).mp
      ⟨h2357, h13⟩
  have h23571317 :=
    (Nat.modEq_and_modEq_iff_modEq_mul
      (by decide : Nat.Coprime (2 * 3 * 5 * 7 * 13) 17)).mp ⟨h235713, h17⟩
  have hfin :=
    (Nat.modEq_and_modEq_iff_modEq_mul
      (by decide : Nat.Coprime (2 * 3 * 5 * 7 * 13 * 17) 241)).mp ⟨h23571317, h241⟩
  rwa [show (2 * 3 * 5 * 7 * 13 * 17 * 241 : ℕ) = 11184810 from by norm_num] at hfin

end infinite_riesel_repdigits

/-- **Infinitely many Riesel repdigits in every base $b > 509203$.** Let $b > 509203$ be a
natural number. Then there are infinitely many Riesel numbers of the form $k(b^t - 1)/(b - 1)$ with
$1 \le k < b$ and $t \ge 1$, that is, $b$-repdigits: the digit $k$ written $t$ times in base $b$.

Source: Bispels, Cohen, Harrington, Lowrance, Pontes, Schaumann and Wong, *On Sierpiński and
Riesel Repdigits and Repintegers*, INTEGERS 26 (2026), Article A12, Corollary 3.8
(`integers-2026-A12-cor-3-8`). -/
public theorem infinite_riesel_repdigits {b : ℕ} (hb : 509203 < b) :
    {N : ℕ | ∃ k t : ℕ, 1 ≤ k ∧ k < b ∧ 1 ≤ t ∧ N = repstring b k 0 t ∧
      IsRieselNumber N}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  set t := 1 + 2684354400 * B with ht_def
  refine ⟨repstring b 509203 0 t, ⟨509203, t, by norm_num, hb, by omega, rfl, ?_⟩, ?_⟩
  · exact infinite_riesel_repdigits.riesel_of_modEq
      (infinite_riesel_repdigits.repstring_modEq_11184810 hb (by omega) ⟨B, by omega⟩)
  · have hsum_ge : t ≤ ∑ i ∈ Finset.range t, b ^ i := by
      calc t = ∑ _i ∈ Finset.range t, 1 := by simp
        _ ≤ ∑ i ∈ Finset.range t, b ^ i :=
          Finset.sum_le_sum fun i _ => Nat.one_le_pow i b (by omega)
    have hle : B ≤ 2684354400 * B := Nat.le_mul_of_pos_left B (by norm_num)
    have hradix : b ^ (Nat.digits b 509203).length = b := by
      rw [Nat.digits_of_lt b 509203 (by decide) hb, List.length_singleton, pow_one]
    rw [repinteger_eq_sum (by omega), hradix]
    calc B < t := by omega
      _ ≤ ∑ i ∈ Finset.range t, b ^ i := hsum_ge
      _ ≤ 509203 * ∑ i ∈ Finset.range t, b ^ i := Nat.le_mul_of_pos_left _ (by norm_num)

end MetaMathlibExt
