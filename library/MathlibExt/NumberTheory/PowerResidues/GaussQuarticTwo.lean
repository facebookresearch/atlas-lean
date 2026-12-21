/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Gauss’s biquadratic criterion for two

## References

* [*Quartic reciprocity*](https://en.wikipedia.org/wiki/Quartic_reciprocity#Gauss), sections Gauss (the representation by a square plus 64 times a square) and Dirichlet (evaluation using ordinary quadratic reciprocity).
-/

namespace ZMod

open scoped NumberTheorySymbols

private lemma fourth_test {p m : ℕ} [Fact p.Prime] (hp : p - 1 = 4 * m) (hm : m ≠ 0)
    {a : ZMod p} (ha : a ≠ 0) : (∃ x, x ^ 4 = a) ↔ a ^ m = 1 := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [← pow_mul, ← hp]; exact pow_card_sub_one_eq_one (fun h ↦ ha (by simp [h]))
  · intro H
    let u := Units.mk0 a ha
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have ho := orderOf_eq_card_of_forall_mem_zpowers hg
    rw [Nat.card_eq_fintype_card, ZMod.card_units, hp] at ho
    obtain ⟨k, hk⟩ : u ∈ Submonoid.powers g := mem_powers_iff_mem_zpowers.mpr (hg u)
    change g ^ k = u at hk
    have h : u ^ m = 1 := Units.ext H
    rw [← hk, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, ho] at h
    obtain ⟨j, hj⟩ := (Nat.mul_dvd_mul_iff_right (Nat.pos_of_ne_zero hm)).mp h
    refine ⟨(g.val) ^ j, ?_⟩; rw [← pow_mul, mul_comm j, ← hj]; exact congrArg Units.val hk

private lemma symbols {p a b : ℕ} [Fact p.Prime] (hp : p % 4 = 1) (he : a ^ 2 + b ^ 2 = p)
    (ha : Odd a) (hs : Odd (a + b)) :
    legendreSym p a = 1 ∧ legendreSym p (a + b : ℕ) = χ₈ (a + b : ℕ) := by
  have hcop : a.Coprime b := by
    apply Nat.isUnit_iff.mp
    apply (Fact.out : p.Prime).prime.squarefree _
    rw [← he, pow_two, pow_two]
    exact dvd_add (mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..))
      (mul_dvd_mul (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..))
  have hz : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = p := by exact_mod_cast he
  have H₁ : (p : ℤ) ≡ (b : ℤ) ^ 2 [ZMOD a] := Int.modEq_iff_dvd.mpr
    ⟨-(a : ℤ), by linear_combination hz⟩
  have H₂ : (p : ℤ) ≡ 2 * (a : ℤ) ^ 2 [ZMOD (a + b : ℕ)] := Int.modEq_iff_dvd.mpr
    ⟨(a : ℤ) - b, by push_cast; linear_combination hz⟩
  constructor
  · rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.quadratic_reciprocity_one_mod_four' ha hp,
      jacobiSym.mod_left' H₁, jacobiSym.sq_one' (by exact_mod_cast hcop.symm)]
  · rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.quadratic_reciprocity_one_mod_four' hs hp,
      jacobiSym.mod_left' H₂, jacobiSym.mul_left, jacobiSym.sq_one' (by
        exact_mod_cast Nat.coprime_self_add_right.mpr hcop), mul_one, jacobiSym.at_two hs]

-- The sign depends only on the coordinates modulo sixteen.
private lemma residues (p a b : ℕ) (he : a ^ 2 + b ^ 2 = p) (ha : a % 2 = 1) (hp : p % 4 = 1) :
    (a + b) % 2 = 1 ∧ (p % 8 = 1 ∧
      (((a + b) % 8 = 1 ∨ (a + b) % 8 = 7) ↔ (p / 8) % 2 = 0) ↔ 8 ∣ b) := by
  let u : Fin 16 := ⟨a % 16, Nat.mod_lt _ (by decide)⟩
  let v : Fin 16 := ⟨b % 16, Nat.mod_lt _ (by decide)⟩
  have H : u.val ^ 2 + v.val ^ 2 ≡ p [MOD 16] := he ▸
    ((Nat.mod_modEq a 16).pow 2).add ((Nat.mod_modEq b 16).pow 2)
  have A : p % 16 = (u.val ^ 2 + v.val ^ 2) % 16 := H.symm
  have tab : ∀ u v : Fin 16, let t := (u.val ^ 2 + v.val ^ 2) % 16
      u.val % 2 = 1 → t % 4 = 1 → (u.val + v.val) % 2 = 1 ∧
      (t % 8 = 1 ∧ (((u.val + v.val) % 8 = 1 ∨ (u.val + v.val) % 8 = 7) ↔ t / 8 = 0) ↔
        v.val % 8 = 0) := by
    decide +kernel
  obtain ⟨s, T⟩ := tab u v (by dsimp [u]; omega) (by omega)
  rw [Nat.dvd_iff_mod_eq_zero]; dsimp only [u, v] at *; omega

private lemma coordinates {p a b : ℕ} [Fact p.Prime] (hp : p % 4 = 1) (he : a ^ 2 + b ^ 2 = p)
    (hao : Odd a) : (∃ x : ZMod p, x ^ 4 = 2) ↔ 8 ∣ b := by
  have pp := (Fact.out : p.Prime).one_lt
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ringChar_zmod_n]; omega)
  have hneg : (-1 : ZMod p) ≠ 1 := neg_one_eq_one_iff.not.mpr (by omega)
  have ⟨hs, T⟩ := residues p a b he (Nat.odd_iff.mp hao) hp
  rw [← T]; by_cases hp8 : p % 8 = 1
  swap
  · simp only [hp8, false_and, iff_false]; rintro ⟨x, h⟩
    have hh : IsSquare (2 : ZMod p) := ⟨x ^ 2, by rw [← h]; ring⟩
    have := (exists_sq_eq_two_iff (p := p) (by omega)).mp hh; omega
  rw [and_iff_right hp8]
  let m := p / 8
  have hm : p = 8 * m + 1 := by dsimp [m]; omega
  have hac : (a : ZMod p) ≠ 0 := by
    apply (natCast_eq_zero_iff a p).not.mpr; apply Nat.not_dvd_of_pos_of_lt hao.pos
    by_contra! H
    nlinarith [Nat.mul_self_le_mul_self H, Nat.mul_self_le_mul_self (show 2 ≤ p by omega)]
  have hmod : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 := by
    have H := congrArg (fun n : ℕ ↦ (n : ZMod p)) he
    simpa using H
  let i := (b : ZMod p) / a
  have hi : i ^ 2 = -1 := by dsimp [i]; field_simp; linear_combination hmod
  have h₁ := symbols hp he hao (Nat.odd_iff.mpr hs)
  have A := legendreSym.eq_pow p (a : ℤ)
  have B := legendreSym.eq_pow p ((a + b : ℕ) : ℤ)
  rw [h₁.1] at A; rw [h₁.2] at B; push_cast at A B
  have J : (1 + i) ^ (p / 2) = (χ₈ (a + b : ℕ) : ZMod p) := by
    have hx : 1 + i = ((a : ZMod p) + b) / a := by dsimp [i]; field_simp
    rw [hx, div_pow, ← A, div_one, ← B, Nat.cast_add]
  have E : (2 : ZMod p) ^ (2 * m) * (-1 : ZMod p) ^ m = (χ₈ (a + b : ℕ) : ZMod p) := by
    rw [← J, show p / 2 = 2 * (2 * m) by omega, pow_mul (1 + i),
      show (1 + i) ^ 2 = 2 * i by linear_combination hi,
      mul_pow, pow_mul i, hi]
  rw [fourth_test (m := 2 * m) (by omega) (by omega) h2]
  have hsg : (2 : ZMod p) ^ (2 * m) = 1 ↔ (χ₈ (a + b : ℕ) : ZMod p) = (-1 : ZMod p) ^ m := by
    rw [← E, mul_eq_right₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]
  rw [hsg, χ₈_nat_eq_if_mod_eight, ite_eq_right (by omega : ¬(a + b) % 2 = 0), neg_one_pow_eq_ite]
  rw [← Nat.even_iff]
  change ((if (a + b) % 8 = 1 ∨ (a + b) % 8 = 7 then (1 : ℤ) else -1 : ℤ) : ZMod p) =
    (if Even m then 1 else -1) ↔ (((a + b) % 8 = 1 ∨ (a + b) % 8 = 7) ↔ Even m)
  by_cases hc : (a + b) % 8 = 1 ∨ (a + b) % 8 = 7 <;> by_cases hpar : Even m <;>
    simp [hc, hpar, hneg, Ne.symm hneg]

/-- **Gauss's criterion for the biquadratic character of two.** If $p\equiv1\pmod4$ is prime,
then $2$ is a fourth power modulo $p$ if and only if $p=a^2+64b^2$ for integers $a,b$.
The coordinates may be taken nonnegative.

Source: [*Quartic reciprocity*](https://en.wikipedia.org/wiki/Quartic_reciprocity#Gauss), sections
Gauss and Dirichlet, for the binary form criterion and the quadratic-reciprocity approach. -/
public theorem exists_pow_four_eq_two_iff {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    (∃ x : ZMod p, x ^ 4 = 2) ↔ ∃ a b : ℕ, p = a ^ 2 + 64 * b ^ 2 := by
  constructor
  · intro H
    obtain ⟨a, b, h⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
    have aux {u v : ℕ} (he : u ^ 2 + v ^ 2 = p) (ho : Odd u) :
        ∃ x y : ℕ, p = x ^ 2 + 64 * y ^ 2 := by
      obtain ⟨t, ht⟩ := (coordinates hp he ho).mp H
      exact ⟨u, t, by rw [← he, ht]; ring⟩
    by_cases hao : Odd a
    · exact aux h hao
    · apply aux (u := b) (v := a) (by rwa [add_comm])
      have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
      rw [← h, Nat.odd_add, Nat.odd_pow_iff (by decide : 2 ≠ 0),
        Nat.even_pow' (by decide : 2 ≠ 0)] at hpodd
      exact Nat.not_even_iff_odd.mp (fun hb ↦ hao (hpodd.mpr hb))
  · rintro ⟨a, b, h⟩
    have he : a ^ 2 + (8 * b) ^ 2 = p := by rw [h]; ring
    have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
    have hb : Even ((8 * b) ^ 2) := (Nat.even_pow' (by decide : 2 ≠ 0)).mpr
      ((by decide : Even (8 : ℕ)).mul_right b)
    rw [← he, Nat.odd_add] at hpodd
    have ha : Odd (a ^ 2) := hpodd.mpr hb
    have ho := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp ha
    exact (coordinates hp he ho).mpr (dvd_mul_right 8 b)

end ZMod
