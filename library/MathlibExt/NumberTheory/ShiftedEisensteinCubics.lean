/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Shifted Eisenstein presentations of pure cubics

## References

* M. Filaseta, [*Math 788F Test*](https://people.math.sc.edu/filaseta/gradcourses/Math788F/Math788FTest2002.pdf),
  Fall 2002, problem 2, and [*Practice Test*](https://people.math.sc.edu/filaseta/gradcourses/Math788F/Math788FPracticeTest.pdf), problem 2.
-/

namespace Polynomial

private noncomputable abbrev shifted (a k : ℤ) : ℤ[X] := (X + C a) ^ 3 + C k

private theorem coeff_test (a k : ℤ) {p : ℕ} (hp : p.Prime) :
    (shifted a k).IsEisensteinAt (Ideal.span {(p : ℤ)}) ↔
      (p : ℤ) ∣ 3 * a ∧ (p : ℤ) ∣ a ^ 3 + k ∧ ¬(p : ℤ) ^ 2 ∣ a ^ 3 + k := by
  have hd : (shifted a k).natDegree = 3 := by
    rw [shifted, natDegree_add_C, natDegree_pow, natDegree_add_C, natDegree_X]
  have hc (i : ℕ) : (shifted a k).coeff i = a ^ (3 - i) * (Nat.choose 3 i : ℤ) +
      (if i = 0 then k else 0) := by simp only [shifted, coeff_add, coeff_X_add_C_pow, coeff_C]
  have h0 : (shifted a k).coeff 0 = a ^ 3 + k := by rw [hc]; norm_num
  have h1 : (shifted a k).coeff 1 = 3 * a ^ 2 := by rw [hc]; norm_num; ring
  have h2 : (shifted a k).coeff 2 = 3 * a := by rw [hc]; norm_num; ring
  have hl : (shifted a k).leadingCoeff = 1 := by rw [leadingCoeff, hd, hc]; norm_num
  rw [isEisensteinAt_iff]
  simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton, hd, hl, h0]
  constructor
  · rintro ⟨_, H, H'⟩; exact ⟨h2 ▸ H (by decide : 2<3), h0 ▸ H (by decide : 0<3), H'⟩
  · rintro ⟨h, hk, hk'⟩
    refine ⟨(Nat.prime_iff_prime_int.mp hp).not_dvd_one, ?_, hk'⟩
    intro i hi; interval_cases i
    · rwa [h0]
    · rw [h1, show 3 * a ^ 2 = 3 * a * a by ring]; exact dvd_mul_of_dvd_left h _
    · rwa [h2]

private theorem three_test (k : ℤ) :
    (∃ a : ℤ, (3 : ℤ) ∣ a ^ 3 + k ∧ ¬(9 : ℤ) ∣ a ^ 3 + k) ↔ k % 9 ≠ 0 ∧ k % 9 ≠ 1 ∧ k % 9 ≠ 8 := by
  have reduce (a : ℤ) := ((Int.mod_modEq a 9).pow 3).add (Int.mod_modEq k 9) |>.dvd
  constructor
  · rintro ⟨a, h, H⟩
    have e := reduce a
    have h' : (3 : ℤ) ∣ (a % 9) ^ 3 + k % 9 := by omega
    have H' : ¬(9 : ℤ) ∣ (a % 9) ^ 3 + k % 9 := by omega
    have aux : ∀ (r t : Fin 9), (3 : ℤ) ∣ (r.val:ℤ) ^ 3 + t.val → ¬(9 : ℤ) ∣ (r.val:ℤ) ^ 3 + t.val →
        t.val ≠ 0 ∧ t.val ≠ 1 ∧ t.val ≠ 8 := by decide +kernel
    let r : Fin 9 := ⟨(a % 9).toNat, by omega⟩
    let t : Fin 9 := ⟨(k % 9).toNat, by omega⟩
    have er : (r.val:ℤ) = a % 9 := by dsimp [r]; omega
    have et : (t.val:ℤ) = k % 9 := by dsimp [t]; omega
    have A := aux r t (by rwa [er, et]) (by rwa [er, et]); omega
  · intro H
    let a := -(k % 9)
    refine ⟨a, ?_⟩
    have e := (Int.mod_modEq k 9).dvd
    generalize ht : k % 9 = t at H e a
    have hb : 0 ≤ t := ht ▸ Int.emod_nonneg k (by decide)
    have hc : t < 9 := ht ▸ Int.emod_lt_of_pos k (by decide)
    dsimp only [a]; rw [ht]; interval_cases t <;> norm_num at * <;> omega

/-- **Shifted Eisenstein criterion for a pure cubic.** Some integral translate of $X^3+k$ is
Eisenstein at $p$ exactly when $p\ne3$ divides $k$ exactly once, or when $p=3$ and $k$ is
not congruent to $0,1,-1$ modulo $9$.

Source: posed as an exercise in M. Filaseta, [*Math 788F Test*](https://people.math.sc.edu/filaseta/gradcourses/Math788F/Math788FTest2002.pdf),
Fall 2002, problem 2 states the necessity of $p=3$ or $p\mid k$; the converse with the exact
valuation and modulus-nine conditions is derived here. -/
public theorem exists_shift_eisenstein_cubic_iff (k : ℤ) {p : ℕ} (hp : p.Prime) :
    (∃ a : ℤ, ((X + C a) ^ 3 + C k : ℤ[X]).IsEisensteinAt (Ideal.span {(p : ℤ)})) ↔
      (p≠3 ∧ (p : ℤ) ∣ k ∧ ¬(p : ℤ) ^ 2 ∣ k) ∨ (p = 3 ∧ k % 9≠0 ∧ k % 9≠1 ∧ k % 9≠8) := by
  change (∃ a, (shifted a k).IsEisensteinAt _) ↔ _
  simp_rw [coeff_test _ _ hp]
  rcases eq_or_ne p 3 with rfl | h₃
  · simpa using three_test k
  · simp only [h₃, false_and, or_false, ne_eq, not_false_eq_true, true_and]
    have hd : ¬(p : ℤ) ∣ 3 := by
      intro h; have H : p ∣ 3 := by exact_mod_cast h
      exact h₃ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp H)
    constructor
    · rintro ⟨a, ha, h, hh⟩
      obtain ⟨b, rfl⟩ := ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp ha).resolve_left hd
      have d : (p : ℤ) ^ 2 ∣ ((p : ℤ) * b) ^ 3 := ⟨p * b ^ 3, by ring⟩
      exact ⟨(Int.dvd_add_right ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans d)).mp h,
        fun he ↦ hh (dvd_add d he)⟩
    · rintro ⟨h, hh⟩; exact ⟨0, by simp [h, hh]⟩

/-- **Eisenstein shifts for $X^3+22$.** The polynomial is already Eisenstein at $2$ and $11$;
translation by $-1$ also gives an Eisenstein form at $3$.

Source: posed as an exercise in M. Filaseta, [*Math 788F Practice Test*](https://people.math.sc.edu/filaseta/gradcourses/Math788F/Math788FPracticeTest.pdf),
problem 2. These explicit shifts are derived here. -/
public theorem eisenstein_shifts_cubic_twenty_two :
    ((X ^ 3 + C 22 : ℤ[X]).IsEisensteinAt (Ideal.span {(2 : ℤ)})) ∧
    ((X ^ 3 + C 22 : ℤ[X]).IsEisensteinAt (Ideal.span {(11 : ℤ)})) ∧
    (((X + C (-1)) ^ 3 + C 22 : ℤ[X]).IsEisensteinAt (Ideal.span {(3 : ℤ)})) := by
  refine ⟨?_, ?_, (coeff_test (-1) 22 (by decide : Nat.Prime 3)).mpr (by decide)⟩
  · simpa [shifted] using (coeff_test 0 22 (by decide : Nat.Prime 2)).mpr (by decide)
  · simpa [shifted] using (coeff_test 0 22 (by decide : Nat.Prime 11)).mpr (by decide)

end Polynomial
