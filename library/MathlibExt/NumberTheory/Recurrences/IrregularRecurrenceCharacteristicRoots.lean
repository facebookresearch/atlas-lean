/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.IrregularRecurrenceDivisibility
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Irregular recurrences and characteristic roots over finite fields

Factoring the initial determinant gives the two characteristic eigenlines. A recurrence whose
initial values lie on one eigenline is geometric. A repeated characteristic root gives one
line; modulo two, direct finite-field arithmetic gives the parity criterion.
Source: Somer and Křížek, *Generalization of a Theorem of Vélez on Uniform Distribution in
Second-Order Linear Recurrences*, INTEGERS 25 (2025), Article A1, Lemma 2.2 (i), (iii), (iv)
and the second sentence of Theorem 2.3 (v).
-/

@[expose] public section

namespace MetaMathlibExt

private theorem geometric_of_initial {K : Type*} [Field K] (a b α : K) (u : ℕ → K)
    (hu : ∀ n, u (n + 2) = a * u (n + 1) + b * u n)
    (hroot : α ^ 2 - a * α - b = 0) (hinit : u 1 = α * u 0) :
    ∀ n, u n = α ^ n * u 0 := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using hinit
  | more n hn hn1 =>
    rw [hu, hn1, hn, pow_succ, pow_succ]
    linear_combination -(α ^ n * u 0) * hroot

private theorem characteristic_lines {a b : ℤ} {w : ℕ → ℤ}
    (hw : ∀ n, w (n + 2) = a * w (n + 1) + b * w n) {p : ℕ} [Fact p.Prime]
    (α β : ZMod p) (hsum : α + β = a) (hprod : α * β = -b) :
    (¬ IsRegularMod w p ↔ (w 1 : ZMod p) = α * w 0 ∨ (w 1 : ZMod p) = β * w 0) ∧
      ((w 1 : ZMod p) = α * w 0 → ∀ n, (w n : ZMod p) = α ^ n * w 0) := by
  have hrec (n : ℕ) : (w (n + 2) : ZMod p) =
      (a : ZMod p) * (w (n + 1) : ZMod p) + (b : ZMod p) * (w n : ZMod p) := by
    simpa only [Int.cast_add, Int.cast_mul] using
      congrArg (fun z : ℤ => (z : ZMod p)) (hw n)
  have hfactor : (w 0 : ZMod p) * (w 2 : ZMod p) - (w 1 : ZMod p) ^ 2 =
      -((w 1 : ZMod p) - α * w 0) * ((w 1 : ZMod p) - β * w 0) := by
    rw [hrec 0]
    linear_combination -(w 0 : ZMod p) * (w 1 : ZMod p) * hsum +
      (w 0 : ZMod p) ^ 2 * hprod
  constructor
  · rw [not_isRegularMod_iff_cast_det_eq_zero, hfactor, mul_eq_zero,
      neg_eq_zero, sub_eq_zero, sub_eq_zero]
  · apply geometric_of_initial (a : ZMod p) (b : ZMod p) α (fun n => (w n : ZMod p)) hrec
    linear_combination α * hsum - hprod

private theorem two_ne_zero_of_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro h
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp h))

/-- **Lemma 2.2 (iii).** Let `p` be an odd prime and `w` satisfy `w_{n+2} = a w_{n+1} + b w_n`, with
`D = a² + 4b`. If `p ∤ b` and `(D/p) = 1` (no `p ∤ gcd(w₀, w₁)` premise is needed),
then the characteristic roots `α, β`
(with `α + β = a`, `αβ = -b`) lie in `ℤ/pℤ`, `αβ ≠ 0`, `w` is `p`-irregular iff `w₁ ≡ α w₀` or
`w₁ ≡ β w₀`, and `w₁ ≡ α w₀` implies `w_n ≡ αⁿ w₀` for all `n` (the `β` case is the same statement
with the roots swapped).

Somer and Křížek (Lemma 2.2 (iii)) assume `p` does not divide both `w 0` and `w 1`; the
broader statement without that hypothesis is derived here.

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Lemma 2.2 (iii) (`integers-2025-A1-lem-2-2`). -/
theorem not_isRegularMod_iff_of_legendreSym_eq_one
    {a b : ℤ} {w : ℕ → ℤ} (hw : ∀ n : ℕ, w (n + 2) = a * w (n + 1) + b * w n) {p : ℕ} [Fact p.Prime]
        (hp2 : p ≠ 2) (hb : ¬ (p : ℤ) ∣ b)
    (hD : legendreSym p (a ^ 2 + 4 * b) = 1) :
    (∃ α β : ZMod p, α + β = a ∧ α * β = -b) ∧
      ∀ α β : ZMod p, α + β = a → α * β = -b →
        α * β ≠ 0 ∧
          (¬ IsRegularMod w p ↔ (w 1 : ZMod p) = α * w 0 ∨ (w 1 : ZMod p) = β * w 0) ∧
          ((w 1 : ZMod p) = α * w 0 → ∀ n : ℕ, (w n : ZMod p) = α ^ n * w 0) := by
  have h2 := two_ne_zero_of_prime hp2
  have hcard := legendreSym.card_sqrts p hp2 (a ^ 2 + 4 * b)
  rw [hD] at hcard
  obtain ⟨δ, hδ⟩ := Finset.card_pos.mp (by omega : 0 <
    ({x : ZMod p | x ^ 2 = ((a ^ 2 + 4 * b : ℤ) : ZMod p)} : Set (ZMod p)).toFinset.card)
  have hsq : δ ^ 2 = (a : ZMod p) ^ 2 + 4 * (b : ZMod p) := by
    simpa only [Set.mem_toFinset, Set.mem_ofPred_eq, Int.cast_add, Int.cast_pow,
      Int.cast_mul, Int.cast_ofNat] using hδ
  refine ⟨?_, ?_⟩
  · refine ⟨((a : ZMod p) + δ) / 2, ((a : ZMod p) - δ) / 2, ?_, ?_⟩
    · field_simp
      ring
    · field_simp
      linear_combination -hsq
  · intro α β hsum hprod
    refine ⟨?_, (characteristic_lines hw α β hsum hprod).1,
      (characteristic_lines hw α β hsum hprod).2⟩
    rw [hprod, neg_ne_zero]
    exact fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h)

/-- **Lemma 2.2 (iv).** If `p` is an odd prime, `p ∤ b`, and `p ∣ D`, then
`a ≢ 0 (mod p)`, `w` is `p`-irregular iff `w₁ ≡ (a/2) w₀ (mod p)`, and in that case
`w_n ≡ (a/2)ⁿ w₀` for all `n`. (The congruence `α ≡ β ≡ a/2` for the characteristic roots is not
formalized.) Here `w_{n+2} = a w_{n+1} + b w_n` and `D = a² + 4b`.

Somer and Křížek (Lemma 2.2 (iv)) assume `p` does not divide both `w 0` and `w 1`; the
broader statement without that hypothesis is derived here.

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Lemma 2.2 (iv) (`integers-2025-A1-lem-2-2`). -/
theorem not_isRegularMod_iff_of_dvd_discr
    {a b : ℤ} {w : ℕ → ℤ} (hw : ∀ n : ℕ, w (n + 2) = a * w (n + 1) + b * w n) {p : ℕ} [Fact p.Prime]
        (hp2 : p ≠ 2) (hb : ¬ (p : ℤ) ∣ b)
    (hD : (p : ℤ) ∣ a ^ 2 + 4 * b) :
    ¬ (p : ℤ) ∣ a ∧
      (¬ IsRegularMod w p ↔ (w 1 : ZMod p) = (a : ZMod p) * (2 : ZMod p)⁻¹ * w 0) ∧
      (¬ IsRegularMod w p →
        ∀ n : ℕ, (w n : ZMod p) = ((a : ZMod p) * (2 : ZMod p)⁻¹) ^ n * w 0) := by
  have h2 := two_ne_zero_of_prime hp2
  have hD' : (a : ZMod p) ^ 2 + 4 * (b : ZMod p) = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + 4 * b) p).mpr hD
    simpa only [Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_ofNat] using h
  let α : ZMod p := (a : ZMod p) * (2 : ZMod p)⁻¹
  have hsum : α + α = a := by dsimp [α]; field_simp; ring
  have hprod : α * α = -b := by
    dsimp [α]
    field_simp
    linear_combination hD'
  have hlines := characteristic_lines hw α α hsum hprod
  refine ⟨?_, ?_, ?_⟩
  · intro ha
    have ha0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr ha
    have hb0 : (b : ZMod p) = 0 := by
      rw [ha0, zero_pow (by decide), zero_add] at hD'
      have h4 : (4 : ZMod p) ≠ 0 := by
        have he : (2 : ZMod p) ^ 2 = 4 := by ring
        rw [← he]
        exact pow_ne_zero 2 h2
      exact (mul_eq_zero.mp hD').resolve_left h4
    exact hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb0)
  · simpa only [or_self] using hlines.1
  · intro hi
    exact hlines.2 ((hlines.1.mp hi).elim id id)

/-- **Theorem 2.3 (v), second sentence.** For integers `a`, `b` and `w` with
`w (n + 2) = a w (n + 1) + b w n` and discriminant `D = a² + 4b`: if `b` is odd and `2 ∣ D`, then
`a` is even and `w` is `2`-regular iff `w₀ ≢ w₁ (mod 2)`. (The first sentence, for odd `p`, is false
as printed and is not formalized; see the audit row.)

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Theorem 2.3 (v) (`integers-2025-A1-thm-2-3`). -/
theorem isRegularMod_two_iff_of_two_dvd_discr
    {a b : ℤ} {w : ℕ → ℤ} (hw : ∀ n : ℕ, w (n + 2) = a * w (n + 1) + b * w n) (hb : ¬ (2 : ℤ) ∣ b)
        (hD : (2 : ℤ) ∣ a ^ 2 + 4 * b) :
    (2 : ℤ) ∣ a ∧ (IsRegularMod w 2 ↔ ¬ w 0 ≡ w 1 [ZMOD 2]) := by
  have hb' : (b : ZMod 2) ≠ 0 := fun h =>
    hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp h)
  have hD' : (a : ZMod 2) ^ 2 + 4 * (b : ZMod 2) = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + 4 * b) 2).mpr hD
    simpa only [Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_ofNat] using h
  have hrec : (w 2 : ZMod 2) =
      (a : ZMod 2) * (w 1 : ZMod 2) + (b : ZMod 2) * (w 0 : ZMod 2) := by
    simpa only [zero_add, Int.cast_add, Int.cast_mul] using
      congrArg (fun z : ℤ => (z : ZMod 2)) (hw 0)
  have hfinite : ∀ a b x y : ZMod 2, b ≠ 0 → a ^ 2 + 4 * b = 0 →
      a = 0 ∧ ((x * (a * y + b * x) - y ^ 2 ≠ 0) ↔ x ≠ y) := by decide
  have h := hfinite (a : ZMod 2) (b : ZMod 2) (w 0 : ZMod 2) (w 1 : ZMod 2) hb' hD'
  refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp h.1, ?_⟩
  have hr : IsRegularMod w 2 ↔
      (w 0 : ZMod 2) * (w 2 : ZMod 2) - (w 1 : ZMod 2) ^ 2 ≠ 0 := by
    simpa only [not_not] using not_congr (not_isRegularMod_iff_cast_det_eq_zero (w := w) (p := 2))
  rw [hr, hrec, h.2]
  exact not_congr (ZMod.intCast_eq_intCast_iff (w 0) (w 1) 2)

end MetaMathlibExt
