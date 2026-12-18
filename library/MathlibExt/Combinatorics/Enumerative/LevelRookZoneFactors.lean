/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.WeightedFilePlacements
import MathlibExt.Combinatorics.Enumerative.LevelRookZoneFactorization
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Zone factors on singleton boards

The zone correction in Barrese–Loehr–Remmel–Sagan's factorization reduces to
the column remainder on singleton boards. Substituting the resulting factors
into the general zone factorization gives the Briggs–Remmel formula.

Source: Kenny Barrese, *Weighted File Placements on Singleton Boards*,
INTEGERS 24 (2024), A58, Section 2.2, Theorems 2 and 3.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

private theorem remainder_zero_before_same_floor {m : ℕ} {b : List ℕ}
    (hb : IsSingletonBoard m b) {i j : ℕ} (hij : i < j) (hj : j < b.length)
    (he : b.getD i 0 / m = b.getD j 0 / m) : b.getD i 0 % m = 0 := by
  by_contra hn
  have hs := hb.2 i (by omega) hn
  have hd := Nat.div_le_div_right (c := m)
    (ferrersColumnHeight_mono hb.1 (i := i + 1) (by omega) hj)
  have hm := Nat.mul_le_mul_right m hd
  rw [← he] at hm
  omega

private theorem no_same_floor_after_last {m : ℕ} {b : List ℕ}
    (hb : b.Pairwise (· ≤ ·)) {i j : ℕ} (hij : i < j) (hj : j < b.length)
    (he : b.getD i 0 / m = b.getD j 0 / m)
    (hlast : i + 1 = b.length ∨ b.getD (i + 1) 0 / m ≠ b.getD i 0 / m) : False := by
  rcases hlast with hlast | hlast
  · omega
  · have h₁ := Nat.div_le_div_right (c := m)
      (ferrersColumnHeight_mono hb (i := i) (j := i + 1) (by omega) (by omega))
    have h₂ := Nat.div_le_div_right (c := m)
      (ferrersColumnHeight_mono hb (i := i + 1) (j := j) (by omega) hj)
    exact hlast (Nat.le_antisymm (by omega) h₁)

/-- If column `i` is the last column in its zone on an m-level singleton board, the sum of
`b_k % m` over columns with `b_k / m = b_i / m` equals `b_i % m`. -/
theorem singleton_zone_remainder {m : ℕ} {b : List ℕ} (hb : IsSingletonBoard m b)
    {i : ℕ} (hi : i < b.length)
    (hlast : i + 1 = b.length ∨ b.getD (i + 1) 0 / m ≠ b.getD i 0 / m) :
    ∑ k ∈ (range b.length).filter (fun k => b.getD k 0 / m = b.getD i 0 / m),
      b.getD k 0 % m = b.getD i 0 % m := by
  apply sum_eq_single i
  · intro k hk hne
    obtain ⟨hk, he⟩ := mem_filter.mp hk
    have hk := mem_range.mp hk
    rcases lt_or_gt_of_ne hne with hki | hik
    · exact remainder_zero_before_same_floor hb hki hi he
    · exact (no_same_floor_after_last hb.1 hik hk he.symm hlast).elim
  · intro hn
    exact (hn (mem_filter.mpr ⟨mem_range.mpr hi, rfl⟩)).elim

/-- At column `i < b.length` of an m-level singleton board, the corrected zone factor
equals the Briggs–Remmel factor `x + b_i - m * i` for every integer `x`. -/
theorem singleton_zone_factor_eq {m : ℕ} {b : List ℕ} (hb : IsSingletonBoard m b)
    {i : ℕ} (hi : i < b.length) (x : ℤ) :
    x + (b.getD i 0 / m * m : ℕ) - m * i +
      (if i + 1 = b.length ∨ b.getD (i + 1) 0 / m ≠ b.getD i 0 / m then
        ∑ k ∈ (range b.length).filter (fun k => b.getD k 0 / m = b.getD i 0 / m),
          ((b.getD k 0 % m : ℕ) : ℤ)
      else 0) = x + b.getD i 0 - m * i := by
  have hd := Nat.div_add_mod (b.getD i 0) m
  rw [Nat.mul_comm m (b.getD i 0 / m)] at hd
  by_cases hlast : i + 1 = b.length ∨ b.getD (i + 1) 0 / m ≠ b.getD i 0 / m
  · rw [ite_eq_left hlast, ← Nat.cast_sum, singleton_zone_remainder hb hi hlast]
    have hd' : ((b.getD i 0 / m * m : ℕ) : ℤ) + (b.getD i 0 % m : ℕ) = b.getD i 0 := by
      exact_mod_cast hd
    omega
  · rw [ite_eq_right hlast]
    have hn : i + 1 < b.length := by omega
    have he : b.getD i 0 / m = b.getD (i + 1) 0 / m := by tauto
    have hr := remainder_zero_before_same_floor hb (Nat.lt_succ_self i) hn he
    rw [hr, Nat.add_zero] at hd
    have hd' : ((b.getD i 0 / m * m : ℕ) : ℤ) = b.getD i 0 := by exact_mod_cast hd
    omega

/-- **Briggs–Remmel factorization on singleton boards.** Let $m \ge 1$ and let
$B = (b_1, \dots, b_n)$ be a singleton board for $m$. Then for every integer $x$,
$$
\sum_{k=0}^{n} r_{k,m}(B)\, x\downarrow_{n-k,m} = \prod_{i=1}^{n} \bigl(x + b_i - m(i-1)\bigr),
$$
where $r_{k,m}(B)$ is the $k$-th $m$-level rook number of $B$ and
$x\downarrow_{k,m} = x(x-m)\cdots(x-(k-1)m)$ is the $m$-falling factorial.

Source: Kenny Barrese, *Weighted File Placements on Singleton Boards*, INTEGERS 24 (2024),
Article A58, Theorem 2 (Briggs and Remmel) (`integers-2024-A58-thm-2`). -/
theorem levelRookNumber_factorization_of_singleton (m : ℕ) (hm : 1 ≤ m)
    (b : List ℕ) (hb : IsSingletonBoard m b) (x : ℤ) :
    ∑ k ∈ range (b.length + 1),
      (levelRookNumber m b k : ℤ) * mFallingFactorial x (b.length - k) m =
      ∏ i ∈ range b.length, (x + b.getD i 0 - m * i) := by
  rw [levelRookNumber_factorization_zones m hm b hb.1 x]
  exact prod_congr rfl fun i hi => singleton_zone_factor_eq hb (mem_range.mp hi) x

end

end MetaMathlibExt
