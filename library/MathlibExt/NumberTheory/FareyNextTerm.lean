/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Farey
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The next-term recurrence for Farey sequences

The determinants of successive neighbor pairs both equal one. The cross-determinant of
the outer pair gives the common multiplier in the numerator and denominator recurrences.

## References

* F. P. Boca, R. N. Gologan and A. Zaharescu, *On the index of Farey sequences*, §1, p. 1,
  [arXiv:math/0201044v3](https://arxiv.org/abs/math/0201044v3).
-/

namespace Farey

/-- **Next Farey term.** For successive terms $a/b,c/d,e/f$ of the order-$n$ Farey sequence,
put $k=\lfloor(n+b)/d\rfloor$. Then $f=kd-b$ and $e=kc-a$.

Source: F. P. Boca, R. N. Gologan and A. Zaharescu, *On the index of Farey sequences*, §1,
p. 1, denominator recurrence before the Farey triangle map,
[arXiv:math/0201044v3](https://arxiv.org/abs/math/0201044v3); the numerator formula is derived here from the same neighboring determinants. -/
public theorem next_term {n : ℕ} {x y z : ℚ} (h : IsFareyNeighbor n x y)
    (h' : IsFareyNeighbor n y z) :
    let k := (n + x.den) / y.den
    z.den = k * y.den - x.den ∧ z.num = (k : ℤ) * y.num - x.num := by
  let D := z.num * x.den - x.num * z.den
  have H : D * (y.den : ℤ) = x.den + z.den := by
    dsimp [D]; linear_combination (x.den : ℤ) * h'.det_eq_one + (z.den : ℤ) * h.det_eq_one
  have H' : D * y.num = x.num + z.num := by
    dsimp [D]; linear_combination x.num * h'.det_eq_one + z.num * h.det_eq_one
  have hd : (0 : ℤ) < y.den := by exact_mod_cast y.den_pos
  have hpos : 0 ≤ D := by nlinarith [Nat.cast_nonneg (α := ℤ) x.den, Nat.cast_nonneg (α := ℤ) z.den]
  let k := D.toNat
  have hk : (k : ℤ) = D := Int.toNat_of_nonneg hpos
  rw [← hk] at H H'
  have hkd : k * y.den = x.den + z.den := by exact_mod_cast H
  have hsum := neighbor_den_sum_gt n y z h'
  have hz := ((mem_fareyFinset_iff n z).mp h'.2.1).2.2
  have he : (n+x.den)/y.den = k := Nat.div_eq_of_lt_le (by omega)
    (by rw [Nat.add_mul, one_mul]; omega)
  dsimp only; rw [he]; exact ⟨by omega, by omega⟩

end Farey
