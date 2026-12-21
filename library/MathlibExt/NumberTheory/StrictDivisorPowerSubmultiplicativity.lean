/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-!
# Strict submultiplicativity of divisor-power sums

## References

* A. Kumar, [*18.781 Theory of Numbers*, solutions to Problem Set 6](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/resources/mit18_781s12_pset6sol/),
  MIT OpenCourseWare, Spring 2012, problem 3, p. 1.
-/

open Finset

namespace ArithmeticFunction

-- Delete (1,p) without losing any divisor of ab: its product is also attained by (p,1).
private theorem strict_sigma {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : ¬a.Coprime b) (k : ℕ) :
    sigma k (a * b) < sigma k a * sigma k b := by
  obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  let S := a.divisors ×ˢ b.divisors
  let m (v : ℕ × ℕ) := v.1 * v.2
  have E : (1, p) ∈ S := mem_product.mpr ⟨Nat.one_mem_divisors.mpr ha.ne',
    Nat.mem_divisors.mpr ⟨hpb, hb.ne'⟩⟩
  have F : (p, 1) ∈ S := mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hpa, ha.ne'⟩,
    Nat.one_mem_divisors.mpr hb.ne'⟩
  have cover : (a * b).divisors ⊆ (S.erase (1, p)).image m := by
    intro d hd
    obtain ⟨x, y, hx, hy, hxy⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hd).1
    by_cases eq : (x, y) = (1, p)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact mem_image.mpr ⟨(y, 1), mem_erase.mpr ⟨by simp [hp.ne_one], F⟩, by simpa [m] using hxy⟩
    · exact mem_image.mpr ⟨(x, y), mem_erase.mpr ⟨eq, mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨hx, ha.ne'⟩, Nat.mem_divisors.mpr ⟨hy, hb.ne'⟩⟩⟩, hxy⟩
  have bound : (∑ d ∈ (a * b).divisors, d ^ k) ≤ ∑ v ∈ S.erase (1, p), (m v) ^ k :=
    (sum_le_sum_of_subset cover).trans (sum_image_le_of_nonneg fun _ _ ↦ Nat.zero_le _)
  have rem := sum_erase_add S (fun v ↦ (m v) ^ k) E
  have pos : 0 < m (1, p) ^ k := by simpa [m] using Nat.pow_pos hp.pos (n := k)
  have total : (∑ v ∈ S, (m v) ^ k) = sigma k a * sigma k b := by
    simp only [S, m, sum_product, sigma_apply, sum_mul_sum, mul_pow]
  rw [← total, sigma_apply]; omega

/-- **Strict submultiplicativity of divisor-power sums.** For positive integers $a,b$ and
$k\ge0$, one has $\sigma_k(ab)\le\sigma_k(a)\sigma_k(b)$, with equality exactly when
$a$ and $b$ are coprime. At $k=0$ this includes the divisor-count function.

Source: A. Kumar, [*18.781 Theory of Numbers*, solutions to Problem Set 6](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/resources/mit18_781s12_pset6sol/),
MIT OCW, Spring 2012, problem 3, p. 1, for the strict inequality when $\gcd(a,b)>1$ (including
$d=\sigma_0$). The coprime case, equality by multiplicativity of $\sigma_k$, is derived here. -/
public theorem sigma_mul_le_and_eq_iff_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    sigma k (a * b) ≤ sigma k a * sigma k b ∧
      (sigma k (a * b) = sigma k a * sigma k b ↔ a.Coprime b) := by
  by_cases h : a.Coprime b
  · rw [isMultiplicative_sigma.map_mul_of_coprime h]; exact ⟨le_rfl, iff_of_true rfl h⟩
  · have H := strict_sigma ha hb h k; exact ⟨H.le, iff_of_false H.ne h⟩

end ArithmeticFunction
