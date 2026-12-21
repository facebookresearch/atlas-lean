/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.KnightVelocity
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace MetaMathlibExt

open Pointwise

@[expose] public section

/--
**King moves.** The king's move set $K \subset \mathbb{Z}^2$ consists of the eight unit
horizontal, vertical and diagonal steps:
$$K = \{(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1)\}.$$

Source: Christian Táfula, *Knights Are 24/13 Times Faster than the King*, The Fibonacci Quarterly
62(3) (2024), definition of `K`.
-/
public def kingMoves : Finset (ℤ × ℤ) :=
  {(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1)}

/--
**Piece distance from a minimal fold.** Let $A \subset \mathbb{Z}^2$ be a finite set, let
$p \in \mathbb{Z}^2$ be nonzero and let $n \ge 1$ be a natural number. If $p$ lies in the
$n$-fold sumset $nA = \{a_1 + \dots + a_n : a_1, \dots, a_n \in A\}$, and every natural number
$h \ge 1$ with $p \in hA$ satisfies $n \le h$, then the piece distance of $p$ for $A$ is $n$.

Source: Christian Táfula, *Knights Are 24/13 Times Faster than the King*, The Fibonacci Quarterly
62(3) (2024), definition of `A(x,y)`.
-/
public theorem pieceDistance_eq_of_mem_of_forall
    (A : Finset (ℤ × ℤ)) (p : ℤ × ℤ) (n : ℕ)
    (hp : p ≠ 0) (hn : 1 ≤ n) (hmem : p ∈ n • A)
    (hmin : ∀ h : ℕ, 1 ≤ h → p ∈ h • A → n ≤ h) :
    pieceDistance A p = n := by
  simp only [pieceDistance, hp, ↓reduceIte]
  apply le_antisymm
  · exact Nat.sInf_le ⟨hn, hmem⟩
  · let hs : ({h : ℕ | 1 ≤ h ∧ p ∈ h • A} : Set ℕ).Nonempty :=
      ⟨n, hn, hmem⟩
    exact hmin _ (Nat.sInf_mem hs).1 (Nat.sInf_mem hs).2

/--
For `k ≤ n`, summing `z` over the first `k` elements of `Fin n` and zero over
the rest gives `k*z`.  This finite-sum identity is used only to assemble an
explicit shortest king path coordinate by coordinate.
Source: Christian Táfula, *Knights Are 24/13 Times Faster than the King*, The Fibonacci Quarterly
62(3) (2024), definitions of `A(x,y)` and `K`.
-/
private theorem sum_fin_indicator_lt (n k : ℕ) (hk : k ≤ n) (z : ℤ) :
    (∑ i : Fin n, if (i : ℕ) < k then z else 0) = (k : ℤ) * z := by
  induction n generalizing k with
  | zero =>
      have : k = 0 := by omega
      subst k
      simp
  | succ n ih =>
      cases k with
      | zero => simp
      | succ k =>
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, Fin.val_succ,
            Nat.succ_lt_succ_iff]
          rw [ih k (by omega)]
          push_cast
          ring

/--
If each of the `h` integers `g i` has absolute value at most `1`, then the natural absolute value
of their sum is at most `h`.
-/
private theorem natAbs_sum_le_of_abs_le_one {h : ℕ} (g : Fin h → ℤ) (hg : ∀ i, |g i| ≤ 1) :
    (∑ i, g i).natAbs ≤ h := by
  rw [← Int.ofNat_le, Int.natCast_natAbs]
  calc
    |∑ i, g i| ≤ ∑ i, |g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin h, (1 : ℤ) := Finset.sum_le_sum fun i _ => hg i
    _ = (h : ℤ) := by simp

/--
Any point in the `h`-fold king sumset has both coordinate absolute values, and
hence their natural maximum, at most `h`.  This formalizes the lower-bound
half of the king's max-norm metric.
Source: Christian Táfula, *Knights Are 24/13 Times Faster than the King*, The Fibonacci Quarterly
62(3) (2024), definitions of `A(x,y)` and `K`.
-/
private theorem king_norm_le_of_mem (p : ℤ × ℤ) (h : ℕ) (hp : p ∈ h • kingMoves) :
    max p.1.natAbs p.2.natAbs ≤ h := by
  rw [Finset.mem_nsmul] at hp
  rcases hp with ⟨f, hf⟩
  rw [List.sum_ofFn] at hf
  subst hf
  have hcoord (j : Fin h) :
      |((f j : ℤ × ℤ).1)| ≤ 1 ∧ |((f j : ℤ × ℤ).2)| ≤ 1 := by
    have hj := (f j).property
    simp only [kingMoves, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with (hj | hj | hj | hj | hj | hj | hj | hj) <;>
      simp_all
  rw [Prod.fst_sum, Prod.snd_sum]
  exact max_le (natAbs_sum_le_of_abs_le_one _ fun i => (hcoord i).1)
    (natAbs_sum_le_of_abs_le_one _ fun i => (hcoord i).2)

/--
If `i < z.natAbs` for some natural number `i`, then the sign of the integer `z` is `1` or `-1`.
-/
private theorem sign_eq_one_or_neg_one_of_lt_natAbs {z : ℤ} {i : ℕ} (h : i < z.natAbs) :
    z.sign = 1 ∨ z.sign = -1 := by
  have hz : z ≠ 0 := by
    intro hz
    simp [hz] at h
  have hsign : |z.sign| = |(1 : ℤ)| := by
    simpa only [abs_one] using Int.abs_sign_of_ne_zero hz
  exact abs_eq_abs.mp hsign

/--
Every integer point belongs to the king sumset whose fold count is its natural
max norm.  The witness takes one signed unit step in each still-unfinished
coordinate, so each step is one of the eight members of `kingMoves`.
Source: Christian Táfula, *Knights Are 24/13 Times Faster than the King*, The Fibonacci Quarterly
62(3) (2024), definitions of `A(x,y)` and `K`.
-/
private theorem king_mem_nsmul_norm (p : ℤ × ℤ) :
    p ∈ max p.1.natAbs p.2.natAbs • kingMoves := by
  let n := max p.1.natAbs p.2.natAbs
  let step : Fin n → ℤ × ℤ := fun i =>
    (if (i : ℕ) < p.1.natAbs then p.1.sign else 0,
      if (i : ℕ) < p.2.natAbs then p.2.sign else 0)
  have hstep (i : Fin n) : step i ∈ kingMoves := by
    by_cases hxi : (i : ℕ) < p.1.natAbs
    · have hsx := sign_eq_one_or_neg_one_of_lt_natAbs hxi
      by_cases hyi : (i : ℕ) < p.2.natAbs
      · have hsy := sign_eq_one_or_neg_one_of_lt_natAbs hyi
        rcases hsx with hsx | hsx <;> rcases hsy with hsy | hsy <;>
          simp [step, hxi, hyi, hsx, hsy, kingMoves]
      · rcases hsx with hsx | hsx <;>
          simp [step, hxi, hyi, hsx, kingMoves]
    · by_cases hyi : (i : ℕ) < p.2.natAbs
      · have hsy := sign_eq_one_or_neg_one_of_lt_natAbs hyi
        rcases hsy with hsy | hsy <;>
          simp [step, hxi, hyi, hsy, kingMoves]
      · have hi := i.isLt
        simp only [n] at hi
        omega
  rw [Finset.mem_nsmul]
  refine ⟨fun i => ⟨step i, hstep i⟩, ?_⟩
  rw [List.sum_ofFn]
  -- In each coordinate, `n` steps of which the first `z.natAbs` equal `sign z` sum to `z`.
  apply Prod.ext <;>
    simp [step, n, Prod.fst_sum, Prod.snd_sum, sum_fin_indicator_lt,
      mul_comm _ (Int.sign _), Int.sign_mul_abs]

/--
**King distance is the max norm.** For every lattice point $p = (x, y) \in \mathbb{Z}^2$, the
piece distance of $p$ for the king's move set $K$ is $\max(|x|, |y|)$.

Source: Christian Táfula, *Knights Are 24/13 Times Faster than the King*, The Fibonacci Quarterly
62(3) (2024), definitions of `A(x,y)` and `K`.
-/
public theorem pieceDistance_kingMoves (p : ℤ × ℤ) :
    pieceDistance kingMoves p = max p.1.natAbs p.2.natAbs := by
  by_cases hp : p = 0
  · subst p
    simp [pieceDistance]
  · apply pieceDistance_eq_of_mem_of_forall
    · exact hp
    · have hpos : max p.1.natAbs p.2.natAbs ≠ 0 := by
        intro hzero
        have hx : p.1 = 0 := Int.natAbs_eq_zero.mp (by omega)
        have hy : p.2 = 0 := Int.natAbs_eq_zero.mp (by omega)
        exact hp (Prod.ext hx hy)
      omega
    · exact king_mem_nsmul_norm p
    · intro h _ hmem
      exact king_norm_le_of_mem p h hmem

/--
**The knight reaches $(1,2)$ in one move.** Let $N \subseteq \mathbb{Z}^2$ be the move set of the
usual knight, consisting of the eight vectors $(\pm 1, \pm 2)$ and $(\pm 2, \pm 1)$. The piece
distance of the point $(1,2)$ for $N$ is $1$.

Source: Christian Táfula, *Knights Are 24/13 Times Faster than the King*, The Fibonacci Quarterly
62(3) (2024), definition of the usual knight following the definition of `N_{a,b}`.
-/
public theorem pieceDistance_knightMoves_one_two :
    pieceDistance (knightMoves 1 2) (1, 2) = 1 := by
  apply pieceDistance_eq_of_mem_of_forall
  · norm_num
  · norm_num
  · simp [knightMoves]
  · intro h hh _
    omega

/--
**The knight needs three moves to reach $(1,0)$.** Let $N \subseteq \mathbb{Z}^2$ be the move set
of the usual knight, consisting of the eight vectors $(\pm 1, \pm 2)$ and $(\pm 2, \pm 1)$. The
piece distance of the point $(1,0)$ for $N$ is $3$.

Source: Christian Táfula, *Knights Are 24/13 Times Faster than the King*, The Fibonacci Quarterly
62(3) (2024), characteristic value for the usual knight.
-/
public theorem pieceDistance_knightMoves_one_zero :
    pieceDistance (knightMoves 1 2) (1, 0) = 3 := by
  apply pieceDistance_eq_of_mem_of_forall
  · norm_num
  · norm_num
  · rw [Finset.mem_nsmul]
    refine ⟨![⟨(1, 2), by simp [knightMoves]⟩,
      ⟨(2, -1), by simp [knightMoves]⟩,
      ⟨(-2, -1), by simp [knightMoves]⟩], ?_⟩
    norm_num [List.sum_ofFn]
  · intro h hh hmem
    by_contra hnot
    have hle : h ≤ 2 := by omega
    interval_cases h
    · simp [knightMoves] at hmem
    · rw [Finset.mem_nsmul] at hmem
      rcases hmem with ⟨f, hf⟩
      have hf0 := (f 0).property
      have hf1 := (f 1).property
      simp only [knightMoves, Finset.mem_insert, Finset.mem_singleton] at hf0 hf1
      rcases hf0 with (h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0) <;>
        rcases hf1 with (h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1) <;>
        simp_all

/--
**The usual knight reaches (1, 1) in two moves.** For the usual knight's move set
$N_{1,2} = \{(\pm 1, \pm 2), (\pm 2, \pm 1)\}$, the piece distance of the point $(1, 1)$ is $2$.

Source: Christian Táfula, *Knights Are 24/13 Times Faster than the King*, The Fibonacci Quarterly
62(3) (2024), characteristic value for the usual knight.
-/
public theorem pieceDistance_knightMoves_one_one :
    pieceDistance (knightMoves 1 2) (1, 1) = 2 := by
  apply pieceDistance_eq_of_mem_of_forall
  · norm_num
  · norm_num
  · rw [Finset.mem_nsmul]
    refine ⟨![⟨(2, -1), by simp [knightMoves]⟩,
      ⟨(-1, 2), by simp [knightMoves]⟩], ?_⟩
    norm_num [List.sum_ofFn]
  · intro h hh hmem
    by_contra hnot
    have hle : h ≤ 1 := by omega
    interval_cases h
    norm_num [Finset.mem_nsmul, knightMoves, List.sum_ofFn] at hmem

/--
**The knight's distance to the origin is zero.** Let $N \subseteq \mathbb{Z}^2$ be the move set of
the usual knight, consisting of the eight vectors $(\pm 1, \pm 2)$ and $(\pm 2, \pm 1)$. The
piece distance of the origin $(0,0)$ for $N$ is $0$.

This holds by the definition of piece distance, which sets the distance at the origin to $0$.

Source: Christian Táfula, *Knights Are 24/13 Times Faster than the King*, The Fibonacci Quarterly
62(3) (2024), definition of `A(0,0)`.
-/
public theorem pieceDistance_knightMoves_zero_zero :
    pieceDistance (knightMoves 1 2) (0, 0) = 0 := by
  simp [pieceDistance]

end

end MetaMathlibExt
