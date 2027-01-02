/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

/-!
# Quadratic congruences at prime powers

Three roots in distinct classes force an extra square factor in the discriminant.
This argument does not require division by the leading coefficient or by two.
-/

namespace Int

open Finset

private lemma dvd_mul_of_not_dvd_diff {p u v : ℤ} (hp : Prime p) {m e : ℕ}
    (h : p ^ m ∣ u * v) (hu : ¬ p ^ (e + 1) ∣ u) :
    p ^ m ∣ p ^ e * v := by
  induction e generalizing u v with
  | zero =>
    simpa using hp.pow_dvd_of_dvd_mul_left m (by simpa using hu) h
  | succ e ih =>
    by_cases hpu : p ∣ u
    · obtain ⟨a, rfl⟩ := hpu
      rw [mul_assoc, mul_left_comm] at h
      have ha : ¬ p ^ (e + 1) ∣ a := fun ha => hu (by
        rw [pow_succ']
        exact mul_dvd_mul_left _ ha)
      rw [pow_succ, mul_assoc]
      exact ih h ha
    · exact dvd_mul_of_dvd_right (hp.pow_dvd_of_dvd_mul_left m hpu h)

private lemma quadratic_chord {p a b c x y : ℤ} (hp : Prime p) {t e : ℕ}
    (hx : p ^ (e + t) ∣ a * x ^ 2 + b * x + c)
    (hy : p ^ (e + t) ∣ a * y ^ 2 + b * y + c)
    (hxy : ¬ p ^ (e + 1) ∣ y - x) :
    p ^ t ∣ a * (x + y) + b := by
  have h : p ^ (e + t) ∣ (y - x) * (a * (x + y) + b) := by
    convert dvd_sub hy hx using 1
    ring
  have hd := dvd_mul_of_not_dvd_diff hp h hxy
  rw [pow_add] at hd
  exact Int.dvd_of_mul_dvd_mul_left (pow_ne_zero _ hp.ne_zero) hd

private lemma discriminant_of_three_roots {p a b c x y z : ℤ} (hp : Prime p) {t e : ℕ}
    (hx : p ^ (e + t) ∣ a * x ^ 2 + b * x + c)
    (hy : p ^ (e + t) ∣ a * y ^ 2 + b * y + c)
    (hz : p ^ (e + t) ∣ a * z ^ 2 + b * z + c)
    (hxy : ¬ p ^ (e + 1) ∣ y - x) (hxz : ¬ p ^ (e + 1) ∣ z - x)
    (hyz : ¬ p ^ (e + 1) ∣ z - y) :
    p ^ (2 * t) ∣ b ^ 2 - 4 * a * c := by
  have h₁ := quadratic_chord hp hx hy hxy
  have h₂ := quadratic_chord hp hx hz hxz
  have h₃ := quadratic_chord hp hy hz hyz
  have ha : p ^ t ∣ (y - x) * a := by
    convert dvd_sub h₃ h₂ using 1
    ring
  have hd : p ^ t ∣ 2 * a * x + b := by
    convert dvd_sub h₁ ha using 1
    ring
  have hpa := dvd_mul_of_not_dvd_diff hp ha hxy
  obtain ⟨k, hk⟩ := hx
  have hq : p ^ (2 * t) ∣ 4 * a * (a * x ^ 2 + b * x + c) := by
    rw [hk, pow_add, two_mul, pow_add,
      show 4 * a * (p ^ e * p ^ t * k) = (p ^ e * a * p ^ t) * (4 * k) by ring]
    exact dvd_mul_of_dvd_left (mul_dvd_mul hpa (dvd_refl _))
  have hs : p ^ (2 * t) ∣ (2 * a * x + b) ^ 2 := by
    rw [mul_comm, pow_mul]
    exact pow_dvd_pow_of_dvd hd _
  convert dvd_sub hs hq using 1
  ring

private lemma card_quadratic_residues {p : ℕ} (hp : p.Prime) (a b c : ℤ) {d m : ℕ}
    (hd : d ≤ m) (hmax : d < m → ¬ (p : ℤ) ^ (2 * (d + 1)) ∣ b ^ 2 - 4 * a * c) :
    ((range (p ^ m)).filter fun x : ℕ =>
      (p : ℤ) ^ m ∣ a * (x : ℤ) ^ 2 + b * x + c).card ≤ 2 * p ^ d := by
  let s := (range (p ^ m)).filter fun x : ℕ =>
    (p : ℤ) ^ m ∣ a * (x : ℤ) ^ 2 + b * x + c
  change s.card ≤ _
  rcases hd.eq_or_lt with rfl | hlt
  · have hs : s.card ≤ p ^ d := (card_filter_le ..).trans_eq (card_range _)
    omega
  let e := m - d - 1
  have he : e + (d + 1) = m := by omega
  let r := p ^ (e + 1)
  have hr : 0 < r := pow_pos hp.pos _
  have hm : p ^ d * r = p ^ m := by rw [← pow_add, show d + (e + 1) = m by omega]
  have hrts (x : ℕ) (hx : x ∈ s) :
      (p : ℤ) ^ (e + (d + 1)) ∣ a * (x : ℤ) ^ 2 + b * x + c := by
    rw [he]
    exact (mem_filter.mp hx).2
  have hdiff (x y : ℕ) (h : x % r ≠ y % r) : ¬ (p : ℤ) ^ (e + 1) ∣ (y : ℤ) - x := by
    rw [← Nat.cast_pow]
    exact mt Nat.modEq_iff_dvd.mpr h
  have hcard : (s.image (· % r)).card ≤ 2 := by
    by_contra! h
    obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := two_lt_card.mp h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hk
    exact hmax hlt (discriminant_of_three_roots (Nat.prime_iff_prime_int.mp hp)
      (hrts x hx) (hrts y hy) (hrts z hz) (hdiff x y hij) (hdiff x z hik) (hdiff y z hjk))
  calc
    s.card ≤ ((s.image (· % r)) ×ˢ range (p ^ d)).card := by
      refine card_le_card_of_injOn (fun x => (x % r, x / r)) ?_ ?_
      · intro x hx
        refine mem_product.mpr ⟨mem_image_of_mem _ hx, mem_range.mpr ?_⟩
        exact (Nat.div_lt_iff_lt_mul hr).mpr (hm ▸ mem_range.mp (mem_filter.mp hx).1)
      · intro x _ y _ h
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
        exact (Nat.mod_add_div x r).symm.trans (by rw [h₁, h₂, Nat.mod_add_div])
    _ ≤ _ := by rw [card_product, card_range]; exact Nat.mul_le_mul_right _ hcard

/-- For a prime p and an integer quadratic of discriminant Δ, the number of solutions
modulo p^m is at most twice p^d for some d ≤ m with p^(2d) dividing Δ. This allows
a zero leading coefficient, zero discriminant, and p = 2. -/
public theorem card_quadratic_mod_prime_pow {p : ℕ} (hp : p.Prime) (a b c : ℤ) (m : ℕ) :
    ∃ d ≤ m, (p : ℤ) ^ (2 * d) ∣ b ^ 2 - 4 * a * c ∧
      ((range (p ^ m)).filter fun x : ℕ =>
        (p : ℤ) ^ m ∣ a * (x : ℤ) ^ 2 + b * x + c).card ≤ 2 * p ^ d := by
  let P (d : ℕ) := (p : ℤ) ^ (2 * d) ∣ b ^ 2 - 4 * a * c
  let _ : DecidablePred P := fun d => by unfold P; infer_instance
  have hd := Nat.findGreatest_le (P := P) m
  refine ⟨_, hd, Nat.findGreatest_spec (P := P) (Nat.zero_le m) (by simp [P]), ?_⟩
  exact card_quadratic_residues hp a b c hd fun h =>
    Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self _) h

end Int
