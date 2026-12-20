/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Legendre composition of two even-discriminant binary forms

## References

* Evan Dummit, [*Number Theory 2*, lecture 36](https://web.northeastern.edu/dummit/teaching_sp21_4527/4527_lecture_36_composition_of_quadratic_forms.pdf), Math 4527, Spring 2021, PDF p. 32, example of Legendre’s composition.
-/

namespace BinaryQuadraticForm

-- Translate the middle coefficient by a multiple of the leading coefficient, after a sign change.
private lemma aligned_value {a b c s B k t d : ℤ} (ha : a ≠ 0) (hs : s ^ 2 = 1)
    (hk : s * b = B + a * k) (hd : a * c - b ^ 2 = d) (ht : a * t = B ^ 2 + d) (x y : ℤ) :
    a * x ^ 2 + 2 * b * x * y + c * y ^ 2 =
      a * (x + k * s * y) ^ 2 + 2 * B * (x + k * s * y) * (s * y) + t * (s * y) ^ 2 := by
  have hlin : a * (x + k * s * y) + B * (s * y) = a * x + b * y := by
    calc
      _ = a * x + (B + a * k) * s * y := by ring
      _ = _ := by rw [← hk]; linear_combination b * y * hs
  apply mul_left_cancel₀ ha
  calc
    _ = (a * x + b * y) ^ 2 + d * y ^ 2 := by linear_combination y ^ 2 * hd
    _ = (a * (x + k * s * y) + B * (s * y)) ^ 2 + d * (s * y) ^ 2 := by
      rw [hlin, mul_pow, hs, one_mul]
    _ = _ := by linear_combination -(s * y) ^ 2 * ht

private lemma product_identity (a A B C x y u v : ℤ) :
    (a * x ^ 2 + 2 * B * x * y + A * C * y ^ 2) *
      (A * u ^ 2 + 2 * B * u * v + a * C * v ^ 2) =
    a * A * (x * u - C * y * v) ^ 2 +
      2 * B * (x * u - C * y * v) * (a * x * v + A * u * y + 2 * B * y * v) +
      C * (a * x * v + A * u * y + 2 * B * y * v) ^ 2 := by ring

/-- **Legendre composition for coprime leading coefficients.** Suppose $a,A>0$ are coprime,
$ac-b^2=Af-e^2=d>0$, and $s,t$ are signs. If $B\equiv sb\pmod a$ and $B\equiv te\pmod A$,
then $B^2+d=aAC$ for an integer $C$. Products of values of $(a,2b,c)$ and $(A,2e,f)$ are values
of $(aA,2B,C)$. Explicitly put $k=(sb-B)/a$, $l=(te-B)/A$, $X=x+ksy$, $Y=sy$,
$U=u+ltv$, $V=tv$. The arguments of the product form are $XU-CYV$ and $aXV+AUY+2BYV$.

Source: Evan Dummit, [*Number Theory 2*, lecture 36](https://web.northeastern.edu/dummit/teaching_sp21_4527/4527_lecture_36_composition_of_quadratic_forms.pdf),
PDF p. 32, Legendre composition with either sign; the explicit substitutions are derived here. -/
public theorem legendre_bilinear_composition {a b c A e f d B s t : ℤ}
    (ha : 0 < a) (hA : 0 < A) (hcop : IsCoprime a A) (hd : 0 < d)
    (h₁ : a * c - b ^ 2 = d) (h₂ : A * f - e ^ 2 = d)
    (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) (hB : B ≡ s * b [ZMOD a]) (hB' : B ≡ t * e [ZMOD A]) :
    ∃ C k l : ℤ, 0 < C ∧ B ^ 2 + d = a * A * C ∧ s * b = B + a * k ∧ t * e = B + A * l ∧
      ∀ x y u v : ℤ,
        let X := x + k * s * y
        let Y := s * y
        let U := u + l * t * v
        let V := t * v
        let m := X * U - C * Y * V
        let n := a * X * V + A * U * Y + 2 * B * Y * V
        (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) * (A * u ^ 2 + 2 * e * u * v + f * v ^ 2) =
          a * A * m ^ 2 + 2 * B * m * n + C * n ^ 2 := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hB
  obtain ⟨l, hl⟩ := Int.modEq_iff_dvd.mp hB'
  have dvd_aux {a b c s k : ℤ} (hd : a * c - b ^ 2 = d) (hs : s ^ 2 = 1)
      (hk : s * b - B = a * k) : a ∣ B ^ 2 + d := by
    refine ⟨c - k * (s * b + B), ?_⟩
    linear_combination -(s * b + B) * hk + b ^ 2 * hs - hd
  obtain ⟨C, hC⟩ := hcop.mul_dvd (dvd_aux h₁ hs hk) (dvd_aux h₂ ht hl)
  have hpos : 0 < C := pos_of_mul_pos_right (hC ▸ add_pos_of_nonneg_of_pos (sq_nonneg B) hd)
    (mul_pos ha hA).le
  refine ⟨C, k, l, hpos, hC, by linarith, by linarith, ?_⟩
  intro x y u v
  dsimp only
  have hAC : a * (A * C) = B ^ 2 + d := by rw [← mul_assoc, ← hC]
  have hCA : A * (a * C) = B ^ 2 + d := by rw [mul_left_comm, hAC]
  rw [aligned_value ha.ne' hs (by linarith : s * b = B + a * k) h₁ hAC x y,
    aligned_value hA.ne' ht (by linarith : t * e = B + A * l) h₂ hCA u v]
  exact product_identity ..

end BinaryQuadraticForm
