/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# Selecting the radicands and the residue characteristics

A prime divisor of `(T (2s)! j)² + 1` cannot occur for two indices from one to `s`.
For the first layer multiply each such prime by its least residue modulo eight.
This makes the product one modulo eight without introducing another large prime.
-/

open Finset Real

namespace MathlibExt.Geometry.Equidistance

private theorem log_factorial (s : ℕ) (hs : 0 < s) : log (s.factorial : ℝ) ≤ (s : ℝ) ^ 2 := by
  have h := log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos s))
    (show (s.factorial : ℝ) ≤ (s : ℝ) ^ s by exact_mod_cast Nat.factorial_le_pow s)
  rw [log_pow] at h
  have he := log_le_sub_one_of_pos (Nat.cast_pos.mpr hs : (0 : ℝ) < s)
  exact h.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

private theorem log_candidate {s T j p : ℕ} (hs : 0 < s) (hT : 0 < T)
    (hj : 0 < j) (hj' : j ≤ s) (hp : p.Prime)
    (hd : p ∣ (T * (2 * s).factorial * j) ^ 2 + 1) :
    log (p : ℝ) ≤ 2 * log T + 11 * (s : ℝ) ^ 2 := by
  have h1 : 1 ≤ (T * (2 * s).factorial * j) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hu : p ≤ 2 * (T * (2 * s).factorial * j) ^ 2 := (Nat.le_of_dvd (by positivity) hd).trans
    (by omega)
  apply (log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hu : (p : ℝ) ≤ _)).trans
  push_cast
  rw [log_mul (by norm_num) (by positivity), log_pow, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  have hf := log_factorial (2 * s) (by omega)
  push_cast at hf ⊢
  have h2 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have h3 := log_le_sub_one_of_pos (Nat.cast_pos.mpr hj : (0 : ℝ) < j)
  have h4 : (j : ℝ) ≤ s := by exact_mod_cast hj'
  have h5 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  nlinarith

private theorem avoids {C j p : ℕ} (hp : p.Prime) (hd : p ∣ (C * j) ^ 2 + 1) : ¬ p ∣ C := by
  intro he
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right ((dvd_mul_of_dvd_left he j).pow
    (by decide : 2 ≠ 0))).mpr hd)

private theorem distinct {s C j k p : ℕ} (hp : p.Prime) (hp' : 2 * s < p)
    (hj : j ≤ s) (hk : k ≤ s) (hj' : p ∣ (C * j) ^ 2 + 1) (hk' : p ∣ (C * k) ^ 2 + 1) :
    j = k := by
  have hnot := avoids hp hj'
  have hle (a b : ℕ) (ha : a ≤ s) (hb : b ≤ s) (hd : p ∣ (C * a) ^ 2 + 1)
      (he : p ∣ (C * b) ^ 2 + 1) : a ≤ b := by
    by_contra! h
    have hh := Nat.dvd_sub hd he
    rw [Nat.add_sub_add_right, mul_pow, mul_pow, ← Nat.mul_sub, Nat.sq_sub_sq] at hh
    rcases hp.dvd_mul.mp hh with hC | h₁
    · exact hnot (hp.dvd_of_dvd_pow hC)
    rcases hp.dvd_mul.mp h₁ with hsum | hsub
    · have := Nat.le_of_dvd (by omega) hsum
      omega
    · have := Nat.le_of_dvd (by omega) hsub
      omega
  exact le_antisymm (hle j k hj hk hj' hk') (hle k j hk hj hk' hj')

private theorem primes (s T : ℕ) (hs : 0 < s) (hT : 0 < T) :
    ∃ Q : Finset ℕ, Q.card = s ∧ ∀ p ∈ Q, p.Prime ∧ 2 * s < p ∧ ¬ p ∣ T ∧
      (∃ a : ℕ, p ∣ a ^ 2 + 1) ∧ log (p : ℝ) ≤ 2 * log T + 11 * (s : ℝ) ^ 2 := by
  let C := T * (2 * s).factorial
  have hC : 0 < C := by unfold C; positivity
  have h (i : Fin s) : ∃ p, Nat.Prime p ∧ p ∣ (C * (i.val + 1)) ^ 2 + 1 := by
    apply Nat.exists_prime_and_dvd
    have : 0 < (C * (i.val + 1)) ^ 2 := by positivity
    omega
  choose p hp hd using h
  have hl (i : Fin s) : 2 * s < p i := by
    by_contra! he
    exact avoids (hp i) (hd i) (dvd_mul_of_dvd_right (Nat.dvd_factorial (hp i).pos he) T)
  have he : Function.Injective p := by
    intro i j hij
    have hj := hd j
    rw [← hij] at hj
    exact Fin.ext (Nat.add_right_cancel (distinct (hp i) (hl i) i.isLt j.isLt (hd i) hj))
  refine ⟨univ.image p, by rw [card_image_of_injective _ he, card_univ, Fintype.card_fin], ?_⟩
  intro q hq
  obtain ⟨i, _, rfl⟩ := mem_image.mp hq
  exact ⟨hp i, hl i, (fun he ↦ avoids (hp i) (hd i) (dvd_mul_of_dvd_left he _)),
    ⟨_, hd i⟩, log_candidate hs hT (Nat.succ_pos _) i.isLt (hp i) (hd i)⟩

private theorem residue {p : ℕ} (hp : p.Prime) (hl : 8 < p) :
    0 < p % 8 ∧ ∃ t, p * (p % 8) = 1 + 8 * t := by
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
  have h : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have he : p * (p % 8) % 8 = 1 := by
    rw [Nat.mul_mod, Nat.mod_mod]
    rcases h with h | h | h | h <;> rw [h]
  exact ⟨by omega, p * (p % 8) / 8, by omega⟩

private theorem independent (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ 8 < p)
    (t : Finset ℕ) (ht : t ⊆ S) (hne : t.Nonempty) : ¬ IsSquare (∏ p ∈ t, p * (p % 8)) := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hp', hl⟩ := hs p (ht hp)
  have hsmall (q) (hq : q ∈ t) : ¬ p ∣ q % 8 := by
    obtain ⟨hq', h₈⟩ := hs q (ht hq)
    intro h
    have := Nat.le_of_dvd (residue hq' h₈).1 h
    omega
  have hother : ¬ p ∣ ∏ q ∈ t.erase p, q * (q % 8) := by
    apply hp'.prime.not_dvd_finsetProd
    intro q hq hd
    obtain ⟨hne, hmem⟩ := mem_erase.mp hq
    exact (hp'.dvd_mul.mp hd).elim
      (fun he ↦ hne (((hs q (ht hmem)).1.dvd_iff_eq hp'.ne_one).mp he)) (hsmall q hmem)
  rintro ⟨x, hx⟩
  rw [← t.mul_prod_erase _ hp, mul_assoc] at hx
  have hd : p ∣ x := hp'.dvd_of_dvd_pow (n := 2) (by rw [sq, ← hx]; exact dvd_mul_right _ _)
  obtain ⟨y, rfl⟩ := hd
  rw [mul_assoc p y, mul_left_cancel_iff_of_pos hp'.pos] at hx
  have he := dvd_mul_of_dvd_right (dvd_mul_right p y) y
  rw [← hx] at he
  exact (hp'.dvd_mul.mp he).elim (hsmall p hp) hother

private theorem product_log (S : Finset ℕ) (f : ℕ → ℕ) (L : ℝ)
    (h : ∀ p ∈ S, 0 < f p ∧ log (f p) ≤ L) :
    0 < S.prod f ∧ log ((S.prod f : ℕ) : ℝ) ≤ S.card * L := by
  refine ⟨prod_pos fun p hp ↦ (h p hp).1, ?_⟩
  rw [Nat.cast_prod, log_prod (fun p hp ↦ Nat.cast_ne_zero.mpr (h p hp).1.ne')]
  simpa using sum_le_card_nsmul S (fun p ↦ log (f p)) L (fun p hp ↦ (h p hp).2)

/-- For `r ≥ 5` one can choose `r` independent radicands congruent to one modulo eight,
indexed by a set `S` of naturals via `p ↦ p * (p % 8)`. Four times their product has logarithm
at most `1000 r³`. Independence means that no nonempty subproduct is a square. -/
public theorem small_radicands (r : ℕ) (hr : 5 ≤ r) :
    ∃ S : Finset ℕ, S.card = r ∧ (∀ p ∈ S, ∃ t, p * (p % 8) = 1 + 8 * t) ∧
      (∀ t ⊆ S, t.Nonempty → ¬ IsSquare (∏ p ∈ t, p * (p % 8))) ∧
      0 < (∏ p ∈ S, p * (p % 8)) ∧
      log ((4 * ∏ p ∈ S, p * (p % 8) : ℕ) : ℝ) ≤ 1000 * (r : ℝ) ^ 3 := by
  obtain ⟨S, hS, hp⟩ := primes r 1 (by omega) one_pos
  have hs (p) (h : p ∈ S) : p.Prime ∧ 8 < p :=
    ⟨(hp p h).1, by have := (hp p h).2.1; omega⟩
  have h1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hc (p) (h : p ∈ S) := residue (hs p h).1 (hs p h).2
  have hprod := product_log S (fun p ↦ p * (p % 8)) (19 * (r : ℝ) ^ 2) (by
    intro p h
    have h8 := (hc p h).1
    have hpos := (hs p h).1.pos
    refine ⟨by positivity, ?_⟩
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]
    have hu := (hp p h).2.2.2.2
    rw [Nat.cast_one, log_one] at hu
    have hle := log_le_sub_one_of_pos (Nat.cast_pos.mpr h8 : (0 : ℝ) < ↑(p % 8))
    have hlt : ((p % 8 : ℕ) : ℝ) < 8 := by exact_mod_cast Nat.mod_lt p (by decide : 0 < 8)
    nlinarith)
  refine ⟨S, hS, fun p h ↦ (hc p h).2, independent S hs, hprod.1, ?_⟩
  have hm := hprod.2
  rw [hS] at hm
  rw [Nat.cast_mul, log_mul (by positivity) (Nat.cast_ne_zero.mpr hprod.1.ne'), Nat.cast_ofNat]
  have he := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  linarith [one_le_pow₀ (n := 3) h1]

/-- For `r ≥ 5` and a positive natural `B` with logarithm at most `1000 r³`, there
are `r⁵` distinct odd primes avoiding `B`, each admitting a square root of `−1`, whose
product is positive with logarithm at most `10000 r¹⁵`. -/
public theorem small_primes (r B : ℕ) (hr : 5 ≤ r) (hb : 0 < B)
    (hl : log B ≤ 1000 * (r : ℝ) ^ 3) :
    ∃ Q : Finset ℕ, Q.card = r ^ 5 ∧
      (∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ B ∧ ∃ a : ℕ, p ∣ a ^ 2 + 1) ∧
      0 < (∏ p ∈ Q, p) ∧ log ((∏ p ∈ Q, p : ℕ) : ℝ) ≤ 10000 * (r : ℝ) ^ 15 := by
  have hr' : 0 < r := by omega
  obtain ⟨Q, hQ, hp⟩ := primes (r ^ 5) B (by positivity) hb
  obtain ⟨hM, hlog⟩ := product_log Q id (2 * log B + 11 * ((r ^ 5 : ℕ) : ℝ) ^ 2)
    (fun p h ↦ ⟨(hp p h).1.pos, (hp p h).2.2.2.2⟩)
  refine ⟨Q, hQ, ?_, hM, hlog.trans ?_⟩
  · intro p h
    obtain ⟨h₁, h₂, h₃, h₄, _⟩ := hp p h
    have : 0 < r ^ 5 := by positivity
    exact ⟨h₁, by omega, h₃, h₄⟩
  · rw [hQ]
    push_cast
    have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr'
    have h3 : (r : ℝ) ^ 3 ≤ (r : ℝ) ^ 10 := pow_le_pow_right₀ h1 (by decide)
    calc
      _ ≤ (r : ℝ) ^ 5 * (10000 * (r : ℝ) ^ 10) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← pow_mul, show 5 * 2 = 10 from rfl]
        linarith [show 0 ≤ (r : ℝ) ^ 10 by positivity]
      _ = _ := by ring

end MathlibExt.Geometry.Equidistance
