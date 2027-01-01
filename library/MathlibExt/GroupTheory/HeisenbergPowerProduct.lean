/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Ring

/-!
# Central coordinate of an ordered product of integer Heisenberg powers
-/

namespace Matrix

private def heis (a b c : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, a, c; 0, 1, b; 0, 0, 1]

private lemma heis_mul (a b c d e f : ℤ) :
    heis a b c * heis d e f = heis (a + d) (b + e) (c + f + a * e) := by
  simp [heis, add_comm, add_left_comm, add_assoc]

private lemma heis_pow (a b c : ℤ) (x : ℕ) :
    heis a b c ^ x = heis (a * x) (b * x) (c * x + a * b * x.choose 2) := by
  induction x with
  | zero => simp [heis, one_fin_three]
  | succ x ih =>
    rw [pow_succ, ih, heis_mul, Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    congr 1 <;> ring

private lemma heis_prod {n : ℕ} (a b c : Fin n → ℤ) :
    (List.ofFn fun i => heis (a i) (b i) (c i)).prod =
      heis (∑ i, a i) (∑ i, b i) ((∑ i, c i) + ∑ i, ∑ j ∈ Finset.Ioi i, a i * b j) := by
  induction n with
  | zero => simp [heis, one_fin_three]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => a i.succ) (fun i => b i.succ)
      (fun i => c i.succ), heis_mul]
    simp only [Fin.sum_univ_succ, Fin.sum_Ioi_zero, Fin.sum_Ioi_succ, Finset.mul_sum]
    congr 1
    ring

open MvPolynomial

/-- For a nonempty family of upper unitriangular integer matrices of size three, let `a`, `b`,
`c` be their entries at `(0, 1)`, `(1, 2)`, `(0, 2)` in zero-based indexing. With natural
exponents `x`, the top-right entry of the product of the powers in increasing index order is
$\sum_i c_i x_i + \sum_i a_i b_i \binom{x_i}{2} + \sum_{i<j} a_i x_i b_j x_j$,
where $\binom{x}{2}=x(x-1)/2$. For fixed matrices this entry is the restriction of a rational
polynomial of total degree at most two.

Source: [D. König, M. Lohrey and G. Zetzsche, *Knapsack and subset sum problems in nilpotent,
polycyclic, and co-context-free groups* (arXiv:1507.05145v1, §6.2, proof of Theorem 6.8,
p. 13)][koenigLohreyZetzsche2016knapsackNilpotent] (not read; unverified). -/
public theorem heisenberg_prod_pow_central {n : ℕ} (a b c : Fin (n + 1) → ℤ) :
    let A (i : Fin (n + 1)) : Matrix (Fin 3) (Fin 3) ℤ := !![1, a i, c i; 0, 1, b i; 0, 0, 1]
    let z (x : Fin (n + 1) → ℕ) := (List.ofFn fun i => A i ^ x i).prod 0 2
    (∀ x, z x = (∑ i, c i * x i) + (∑ i, a i * b i * (x i).choose 2) +
      ∑ i, ∑ j ∈ Finset.Ioi i, a i * x i * (b j * x j)) ∧
    ∃ p : MvPolynomial (Fin (n + 1)) ℚ, p.totalDegree ≤ 2 ∧
      ∀ x, eval (fun i => (x i : ℚ)) p = (z x : ℚ) := by
  intro A z
  have hz (x : Fin (n + 1) → ℕ) : z x = (∑ i, c i * x i) +
      (∑ i, a i * b i * (x i).choose 2) + ∑ i, ∑ j ∈ Finset.Ioi i, a i * x i * (b j * x j) := by
    change (List.ofFn fun i => heis (a i) (b i) (c i) ^ x i).prod 0 2 = _
    simp only [heis_pow, heis_prod, Finset.sum_add_distrib]
    rfl
  refine ⟨hz, (∑ i, C (c i : ℚ) * X i) +
    (∑ i, C ((a i : ℚ) * b i) * (X i * (X i - 1) * C (2 : ℚ)⁻¹)) +
    (∑ i, ∑ j ∈ Finset.Ioi i, C (a i : ℚ) * X i * (C (b j : ℚ) * X j)), ?_, ?_⟩
  · have hlin (k : ℚ) (i : Fin (n + 1)) : (C k * X i).totalDegree ≤ 1 :=
      (totalDegree_mul ..).trans (by rw [totalDegree_C, totalDegree_X])
    refine (totalDegree_add ..).trans (max_le ((totalDegree_add ..).trans (max_le ?_ ?_)) ?_)
    · exact totalDegree_finsetSum_le fun i _ => (hlin _ i).trans (by decide)
    · apply totalDegree_finsetSum_le
      intro i _
      refine (totalDegree_mul ..).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_mul ..).trans ?_
      rw [totalDegree_C, add_zero]
      have hsub : (X i - 1 : MvPolynomial (Fin (n + 1)) ℚ).totalDegree ≤ 1 :=
        (totalDegree_sub ..).trans (by simp)
      exact (totalDegree_mul ..).trans (Nat.add_le_add (totalDegree_X i).le hsub)
    · exact totalDegree_finsetSum_le fun i _ => totalDegree_finsetSum_le fun j _ =>
        (totalDegree_mul ..).trans (Nat.add_le_add (hlin _ i) (hlin _ j))
  · intro x
    simp [hz, map_sum, Nat.cast_choose_two, div_eq_mul_inv]

end Matrix
