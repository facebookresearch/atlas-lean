/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Alternating binomial moments

Pascal's identity reduces the first two moments of the signed binomial row to ordinary
harmonic sums. The last index in the prime row is omitted before reduction modulo $p^5$.
-/

namespace MathlibExt.NumberTheory.AperyCongruences

open Finset

private abbrev R (p : ℕ) := ZMod (p ^ 5)
private abbrev row (p n j : ℕ) : R p := (-1) ^ j * n.choose (j + 1)
private abbrev prev (p n j : ℕ) : R p := (-1) ^ j * n.choose j
private abbrev x (p j : ℕ) : R p := p * ((j + 1 : ℕ) : R p)⁻¹

private lemma total (p : ℕ) {n : ℕ} (hn : n ≠ 0) :
    ∑ j ∈ range n, row p n j = 1 := by
  have h : (∑ j ∈ range (n + 1), (-1 : R p) ^ j * n.choose j) = 0 := by
    simpa only [map_sum, map_mul, map_pow, map_neg, map_one, map_natCast, map_zero] using
      congrArg (Int.castRingHom (R p)) (Int.alternating_sum_range_choose_of_ne hn)
  rw [sum_range_succ'] at h
  simp [pow_succ] at h
  dsimp only [row]
  linear_combination -h

private lemma lift_row {p n j : ℕ} (hp : p.Prime) (hn : n < p - 1) (hj : j ≤ n) :
    prev p n j * x p j = x p n * row p (n + 1) j := by
  have h := congrArg (Nat.cast : ℕ → R p) (Nat.add_one_mul_choose_eq n j)
  simp only [Nat.cast_mul] at h
  have un := ZMod.coe_mul_inv_eq_one (n + 1)
    ((Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm.pow_right 5)
  have uj := ZMod.coe_mul_inv_eq_one (j + 1)
    ((Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm.pow_right 5)
  dsimp only [prev, x, row]
  grind only

private lemma pascal_sum (p n : ℕ) (w : ℕ → R p) :
    ∑ j ∈ range (n + 1), row p (n + 1) j * w j =
      (∑ j ∈ range n, row p n j * w j) + ∑ j ∈ range (n + 1), prev p n j * w j := by
  simp only [row, prev, Nat.choose_succ_succ', Nat.cast_add, mul_add, add_mul, sum_add_distrib]
  rw [add_comm]
  congr 1
  simp [sum_range_succ]

private lemma prefix_moments {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n ≤ p - 1) :
    (∑ j ∈ range n, row p n j * x p j) = ∑ j ∈ range n, x p j ∧
    2 * (∑ j ∈ range n, row p n j * x p j ^ 2) =
      (∑ j ∈ range n, x p j) ^ 2 + ∑ j ∈ range n, x p j ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hstep (j : ℕ) (hj : j ∈ range (n + 1)) :=
      lift_row hp (by omega : n < p - 1) (Nat.le_of_lt_succ (mem_range.mp hj))
    have hf : (∑ j ∈ range (n + 1), row p (n + 1) j * x p j) =
        ∑ j ∈ range (n + 1), x p j := by
      rw [pascal_sum, sum_congr rfl hstep, ← mul_sum, total p (by omega), mul_one, h1,
        sum_range_succ (x p)]
    refine ⟨hf, ?_⟩
    have hg (j : ℕ) (hj : j ∈ range (n + 1)) : prev p n j * x p j ^ 2 =
        x p n * (row p (n + 1) j * x p j) := by linear_combination x p j * hstep j hj
    rw [pascal_sum, sum_congr rfl hg, ← mul_sum, hf, sum_range_succ (x p),
      sum_range_succ (fun j ↦ x p j ^ 2)]
    linear_combination h2

/-- **Truncated prime row.** For an odd prime $p$, write $x_k=p/k$ in $\mathbb Z/p^5$ and
$c_k=(-1)^{k-1}\binom pk$. Over $1\le k<p$, the first moment $\sum c_kx_k$ equals
$\sum x_k$, and twice the second equals $(\sum x_k)^2+\sum x_k^2+2\sum x_k$.

Source: [P. Bala, *A357960* (Conjecture 1)][oeisA357960] for the target; derived here. -/
public theorem binomial_moments {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    let x := fun j : ℕ ↦ (p : ZMod (p ^ 5)) * ((j + 1 : ℕ) : ZMod (p ^ 5))⁻¹
    let c := fun j : ℕ ↦ (-1 : ZMod (p ^ 5)) ^ j * p.choose (j + 1)
    let n := p - 1
    (∑ j ∈ range n, c j * x j) = (∑ j ∈ range n, x j) ∧
      2 * (∑ j ∈ range n, c j * x j ^ 2) =
        (∑ j ∈ range n, x j) ^ 2 + (∑ j ∈ range n, x j ^ 2) + 2 * ∑ j ∈ range n, x j := by
  let n := p - 1
  have hn : n + 1 = p := Nat.sub_add_cancel hp.pos
  have he : Even n := by obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega); exact ⟨t, by omega⟩
  have hc : ∑ j ∈ range n, row p p j = 0 := by
    have ht := total p hp.ne_zero
    rw [← congrArg range hn, sum_range_succ] at ht
    simpa [row, hn, he.neg_one_pow] using ht
  have ha (j : ℕ) (hj : j ∈ range n) : prev p n j * x p j = row p p j := by
    have hb := congrArg (Nat.cast : ℕ → R p) (Nat.add_one_mul_choose_eq n j)
    simp only [hn, Nat.cast_mul] at hb
    have hu := ZMod.coe_mul_inv_eq_one (j + 1)
      ((Nat.coprime_of_lt_prime (by omega)
        (by have h := mem_range.mp hj; omega) hp).symm.pow_right 5)
    dsimp only [prev, x, row]
    grind only
  have hadd (w : ℕ → R p) : (∑ j ∈ range n, row p p j * w j) =
      (∑ j ∈ range n, row p n j * w j) + ∑ j ∈ range n, prev p n j * w j := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    dsimp only [row, prev]
    rw [← congrArg (fun k : ℕ ↦ k.choose (j + 1)) hn, Nat.choose_succ_succ', Nat.cast_add]
    ring
  have hpre := prefix_moments hp n (by rfl)
  have h1 : (∑ j ∈ range n, row p p j * x p j) = ∑ j ∈ range n, x p j := by
    rw [hadd, sum_congr rfl ha, hc, add_zero, hpre.1]
  refine ⟨h1, ?_⟩
  have hb (j : ℕ) (hj : j ∈ range n) : prev p n j * x p j ^ 2 = row p p j * x p j := by
    linear_combination x p j * ha j hj
  change 2 * (∑ j ∈ range n, row p p j * x p j ^ 2) = _
  rw [hadd, sum_congr rfl hb, h1]
  linear_combination hpre.2

end MathlibExt.NumberTheory.AperyCongruences
