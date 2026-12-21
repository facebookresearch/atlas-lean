/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PolygonalNumber
import Mathlib.Tactic

/-!
# Recognizing polygonal numbers by a discriminant

## References

* E. W. Weisstein, [*Polygonal Number*](https://mathworld.wolfram.com/PolygonalNumber.html),
  equations (7)–(9).
-/

namespace Nat

private theorem polygonal_discriminant (s m : ℕ) (hs : 3 ≤ s) :
    8 * ((s : ℤ) - 2) * (polygonalNumber s m : ℤ) + ((s : ℤ) - 4) ^ 2 =
      (2 * ((s : ℤ) - 2) * m - ((s : ℤ) - 4)) ^ 2 := by
  have H : 2 * m.choose 2 + m = m ^ 2 := by simpa [polygonalNumber_eq] using polygonalNumber_four m
  have e : 2 * (m.choose 2 : ℤ) + m = (m : ℤ) ^ 2 := by exact_mod_cast H
  rw [polygonalNumber_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ s)]
  push_cast; linear_combination 4 * ((s : ℤ) - 2) ^ 2 * e

/-- **Discriminant test for polygonal numbers.** Let $s\ge3$ and $N>0$. Then $N$ is an
$s$-gonal number if and only if $8(s-2)N+(s-4)^2$ has a nonnegative integral square root $R$
with $2(s-2)\mid R+s-4$.

Source: E. W. Weisstein, [*Polygonal Number*](https://mathworld.wolfram.com/PolygonalNumber.html),
equations (7)–(9) and the recognition criterion following (9). -/
public theorem exists_polygonalNumber_eq_iff_discriminant {s n : ℕ} (hs : 3 ≤ s) (hn : 0 < n) :
    (∃ m : ℕ, polygonalNumber s m = n) ↔ ∃ R : ℤ, 0 ≤ R ∧
      R ^ 2 = 8 * ((s : ℤ) - 2) * n + ((s : ℤ) - 4) ^ 2 ∧ 2 * ((s : ℤ) - 2) ∣ R + s - 4 := by
  have hs' : 0 < (s : ℤ) - 2 := by omega
  constructor
  · rintro ⟨m, rfl⟩
    have hm : 0 < m := by by_contra! H; simp [show m = 0 by omega, polygonalNumber_eq] at hn
    refine ⟨2 * ((s : ℤ) - 2) * m - ((s : ℤ) - 4), ?_, (polygonal_discriminant s m hs).symm, ?_⟩
    · nlinarith [mul_nonneg hs'.le (show (0 : ℤ) ≤ (m : ℤ) - 1 by omega)]
    · exact ⟨m, by ring⟩
  · rintro ⟨R, hR, he, m, hm⟩
    have hm₀ : 0 ≤ m := by
      by_contra! H
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hs'.le (show m + 1 ≤ 0 by omega)]
    lift m to ℕ using hm₀
    refine ⟨m, ?_⟩
    have H := polygonal_discriminant s m hs
    rw [show 2 * ((s : ℤ) - 2) * m - ((s : ℤ) - 4) = R by linarith] at H
    have h := (mul_left_cancel₀ (mul_ne_zero (by decide : (8 : ℤ) ≠ 0) hs'.ne')
      (show 8 * ((s : ℤ)-2) * polygonalNumber s m = 8 * ((s : ℤ)-2) * n by linarith))
    exact_mod_cast h

end Nat
