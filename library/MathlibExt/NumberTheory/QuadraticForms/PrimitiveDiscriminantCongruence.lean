/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.AlignedForms
import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.Int.Basic

/-!
# Representability and square roots of the discriminant

## References

* Evan Dummit, [*Number Theory 2*, lecture 35](https://web.northeastern.edu/dummit/teaching_sp21_4527/4527_lecture_35_binary_quadratic_forms.pdf), Math 4527, Spring 2021, PDF pp. 9–12, proposition on representations at a fixed discriminant.
-/

namespace BinaryQuadraticForm

/-- **Primitive representation at a fixed discriminant.** A form $ax^2+bxy+cy^2$ of discriminant
$D$ represents $n$ at a pair of coprime integer coordinates for some integral coefficients if and
only if $t^2\equiv D\pmod{4n}$ for some integer $t$.

The source assumes $D\ne0$, $D\equiv0,1\pmod4$ and $n\ne0$; the form for all integers $D$ and $n$
is derived here.

Source: Evan Dummit,
[*Number Theory 2*, lecture 35](https://web.northeastern.edu/dummit/teaching_sp21_4527/4527_lecture_35_binary_quadratic_forms.pdf),
PDF pp. 9–12, proposition on representations of integers by forms of a fixed discriminant. -/
public theorem exists_primitive_representation_iff (D n : ℤ) :
    (∃ a b c x y : ℤ, discrim a b c = D ∧ Int.gcd x y = 1 ∧ a * x ^ 2 + b * x * y + c * y ^ 2 = n) ↔
      ∃ t : ℤ, 4 * n ∣ t ^ 2 - D := by
  constructor
  · rintro ⟨a, b, c, x, y, hD, hg, rfl⟩
    obtain ⟨t, v, -, hv⟩ := exists_properlyEquivalent_fst_eq (a, b, c) hg
    refine ⟨t, v, ?_⟩
    dsimp [discrim] at hv hD
    linear_combination hv + hD
  · rintro ⟨t, v, hv⟩
    refine ⟨n, t, v, 1, 0, ?_, by decide, by ring⟩
    dsimp [discrim]
    linear_combination hv

private lemma coprime_of_rep_prime {a b c x y : ℤ} {p : ℕ} (hp : p.Prime)
    (h : a * x ^ 2 + b * x * y + c * y ^ 2 = p) : Int.gcd x y = 1 := by
  let g := Int.gcd x y
  obtain ⟨r, hr⟩ := Int.gcd_dvd_left x y
  obtain ⟨s, hs⟩ := Int.gcd_dvd_right x y
  have hd : (g : ℤ) * g ∣ (p : ℤ) := by
    refine ⟨a * r ^ 2 + b * r * s + c * s ^ 2, ?_⟩
    calc
      (p : ℤ) = a * x ^ 2 + b * x * y + c * y ^ 2 := h.symm
      _ = _ := by
        change x = (g : ℤ) * r at hr
        change y = (g : ℤ) * s at hs
        rw [hr, hs]; ring
  have hunit := (Nat.prime_iff_prime_int.mp hp).squarefree _ hd
  simpa [Int.isUnit_iff_natAbs_eq] using hunit

/-- **Primes represented at a fixed discriminant.** If $p$ is an odd prime and $D$ is zero or
one modulo four, some integral form of discriminant $D$ represents $p$ if and only if $D$ is a
square modulo $p$, including the zero residue.

The source assumes $D\ne0$; the case $D=0$ is derived here.

Source: Evan Dummit,
[*Number Theory 2*, lecture 35](https://web.northeastern.edu/dummit/teaching_sp21_4527/4527_lecture_35_binary_quadratic_forms.pdf),
PDF pp. 9–12, proposition on representations of integers by forms of a fixed discriminant. -/
public theorem exists_representation_prime_iff {p : ℕ} (hp : p.Prime) (ho : Odd p) {D : ℤ}
    (hD : D % 4 = 0 ∨ D % 4 = 1) :
    (∃ a b c x y : ℤ, discrim a b c = D ∧ a * x ^ 2 + b * x * y + c * y ^ 2 = p) ↔
      ∃ t : ℤ, (p : ℤ) ∣ t ^ 2 - D := by
  constructor
  · rintro ⟨a, b, c, x, y, hd, h⟩
    obtain ⟨t, ht⟩ := (exists_primitive_representation_iff D p).mp
      ⟨a, b, c, x, y, hd, coprime_of_rep_prime hp h, h⟩
    exact ⟨t, dvd_trans (dvd_mul_left _ _) ht⟩
  · rintro ⟨t, ht⟩
    have hp4 : Nat.Coprime 4 p := by simpa using ho.coprime_two_left.pow_left 2
    let u := t + (D - t) * (p : ℤ) ^ 2
    have hu : u ≡ t [ZMOD (p : ℤ)] := by
      rw [Int.modEq_iff_dvd]; use -(D - t) * p; dsimp [u]; ring
    have hu4 : u ≡ D [ZMOD 4] := by
      obtain ⟨k, hk⟩ := ho
      have he : (p : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
      rw [Int.modEq_iff_dvd]; use -(D - t) * ((k : ℤ) ^ 2 + k); dsimp [u]; rw [he]; ring
    have hd4 : D ^ 2 ≡ D [ZMOD 4] := by
      change D ^ 2 % 4 = D % 4
      rw [pow_two, Int.mul_emod]; rcases hD with h | h <;> rw [h] <;> decide
    have hc : (4 : ℤ).natAbs.Coprime (p : ℤ).natAbs := by simpa using hp4
    have hprod := (Int.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨(hu4.pow 2).trans hd4, (hu.pow 2).trans (Int.modEq_iff_dvd.mpr ht).symm⟩
    have H := (exists_primitive_representation_iff D p).mpr ⟨u, Int.modEq_iff_dvd.mp hprod.symm⟩
    obtain ⟨a, b, c, x, y, hd, -, h⟩ := H
    exact ⟨a, b, c, x, y, hd, h⟩

end BinaryQuadraticForm
