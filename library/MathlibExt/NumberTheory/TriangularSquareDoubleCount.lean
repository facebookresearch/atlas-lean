/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PolygonalNumber
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# A mixed representation with the same count as two triangular numbers

## References

* Z.-W. Sun, [*Mixed sums of squares and triangular numbers*](https://arxiv.org/pdf/math/0505128v9#page=3),
  Lemma 1, equation (3), pp. 3–4.
-/

namespace Nat.TriangularMixed

private abbrev T := Nat.polygonalNumber 3

-- Identify the two integer indices i and −1−i that yield the same triangular number.
private def idx (i : ℤ) : ℕ := if 0 ≤ i then i.toNat else (-1 - i).toNat

private theorem idx_eq {i j : ℤ} : idx i = idx j ↔ i = j ∨ i = -1 - j := by
  unfold idx; split_ifs <;> omega

private theorem twice (k : ℕ) : (2 : ℤ) * T k = (k : ℤ) * (k + 1) := by
  exact_mod_cast (show 2 * T k = k * (k + 1) by
    rw [T, Nat.polygonalNumber_three, Nat.mul_div_cancel' (k.two_dvd_mul_add_one)])

private theorem twice_idx (i : ℤ) : (2 : ℤ) * T (idx i) = i * (i + 1) := by
  rw [twice]; unfold idx; split_ifs with hi
  · rw [Int.toNat_of_nonneg hi]
  · rw [Int.toNat_of_nonneg (by omega)]; ring

private def splitPair (p : ℤ × ℕ) : ℕ × ℕ := (idx (p.2 + p.1), idx (p.2 - p.1))

private theorem split_injective : Function.Injective splitPair := by
  rintro ⟨x, z⟩ ⟨w, t⟩ h
  change (idx ((z : ℤ) + x), idx ((z : ℤ) - x)) = (idx ((t : ℤ) + w), idx ((t : ℤ) - w)) at h
  rw [Prod.mk.injEq, idx_eq, idx_eq] at h
  rcases h with ⟨h₁ | h₁, h₂ | h₂⟩ <;> apply Prod.ext <;> dsimp <;> omega

private theorem split_surjective : Function.Surjective splitPair := by
  rintro ⟨a, b⟩
  have liftPair (u v : ℤ) (hu : idx u = a) (hv : idx v = b) (he : (u + v) % 2 = 0)
      (hp : 0 ≤ u + v) : ∃ p, splitPair p = (a, b) := by
    let z := ((u + v) / 2).toNat
    have hz : (z : ℤ) = (u + v) / 2 := by dsimp [z]; omega
    refine ⟨((u - v) / 2, z), ?_⟩
    dsimp only [splitPair]; rw [hz, show (u + v) / 2 + (u - v) / 2 = u by omega,
      show (u + v) / 2 - (u - v) / 2 = v by omega, hu, hv]
  have H (u v : ℤ) (hu : idx u = a) (hv : idx v = b) (he : (u + v) % 2 = 0) :
      ∃ p, splitPair p = (a, b) := by
    by_cases hp : 0 ≤ u + v
    · exact liftPair u v hu hv he hp
    · apply liftPair (-1 - u) (-1 - v) ((idx_eq.mpr (Or.inr rfl)).trans hu)
        ((idx_eq.mpr (Or.inr rfl)).trans hv) <;> omega
  have ha : idx (a : ℤ) = a := by simp [idx]
  have hb : idx (b : ℤ) = b := by simp [idx]
  by_cases h : ((a : ℤ) + b) % 2 = 0
  · exact H a b ha hb h
  · exact H a (-1 - b) ha ((idx_eq.mpr (Or.inr rfl)).trans hb) (by omega)

/-- **Two triangular numbers versus a square and a doubled triangular number.** For every
$n\ge0$, the number of ordered pairs of nonnegative indices with $T_a+T_b=n$ equals the number
of pairs $(x,z)\in\mathbb Z\times\mathbb N$ with $x^2+2T_z=n$.

Source: Z.-W. Sun, [*Mixed sums of squares and triangular numbers*](https://arxiv.org/pdf/math/0505128v9#page=3),
Lemma 1, equation (3), pp. 3–4 of the preprint. -/
public theorem _root_.Nat.card_two_triangular_eq_square_add_twice (n : ℕ) :
    Nat.card {p : ℕ × ℕ // polygonalNumber 3 p.1 + polygonalNumber 3 p.2 = n} =
      Nat.card {p : ℤ × ℕ // p.1 ^ 2 + 2 * (polygonalNumber 3 p.2 : ℤ) = n} := by
  let e := Equiv.ofBijective splitPair ⟨split_injective, split_surjective⟩
  symm
  apply Nat.card_congr (e.subtypeEquiv _)
  rintro ⟨x, z⟩
  change x ^ 2 + 2 * (T z : ℤ) = n ↔ T (idx ((z : ℤ) + x)) + T (idx ((z : ℤ) - x)) = n
  have he : (T (idx ((z : ℤ) + x)) : ℤ) + T (idx ((z : ℤ) - x)) = x ^ 2 + 2 * T z := by
    nlinarith only [twice_idx ((z : ℤ) + x), twice_idx ((z : ℤ) - x), twice z]
  rw [← he]; exact_mod_cast Iff.rfl

end Nat.TriangularMixed
