/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Complexity.ThresholdCircuits

open Finset
open scoped BigOperators

open BooleanCube

private lemma paritySum (k : ℕ) : (-1 : ℝ)^k = 1 + ∑ j ∈ range k, 2 * (-1 : ℝ)^(j+1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,pow_succ]; rw [← add_assoc, ← ih]; ring

/-- **Replacing the parity layer by threshold gates.** A real threshold score using $s$
parities of $n$ input signs can be written as an offset plus a weighted sum of $sn$ Boolean
threshold gates with outputs in $\{0,1\}$. The gates for a parity ask whether its number of
negative inputs reaches each cutoff from one to $n$. The replacement preserves the real score
before the final sign.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 5.12(a–b), p. 135, asks for a threshold-of-thresholds simulation
using at most $2ns$ gates. The score-preserving identity with $sn$ zero-one lower gates and an
offset is proved here. -/
theorem threshold_of_parities_simulation {n s : ℕ} (sets : Fin s → Finset (Fin n))
    (w : Fin s → ℝ) (offset : ℝ) : ∃ (c : ℝ) (v : Fin s × Fin n → ℝ), ∀ x : BoolCube n,
      offset + ∑ i, w i * cubeChi n (sets i) x = c + ∑ g : Fin s × Fin n,
        v g * (if g.2.val + 1 ≤ ((sets g.1).filter (fun j => x j = false)).card then 1 else 0) := by
  classical
  refine ⟨offset + ∑ i, w i,fun g => w g.1 * (2 * (-1 : ℝ)^(g.2.val+1)),fun x => ?_⟩
  let count i := ((sets i).filter (fun j => x j = false)).card
  have chi i : cubeChi n (sets i) x = (-1 : ℝ)^count i := by
    have val j : cubeVal (x j) = if x j = false then -1 else 1 := by cases x j <;> simp
    simp only [cubeChi,val, ← prod_filter,prod_const,count]
  have trunc (k : ℕ) (le : k ≤ n) :
      (∑ j : Fin n, 2 * (-1 : ℝ)^(j.val+1) * (if j.val+1 ≤ k then 1 else 0)) =
        ∑ j ∈ range k, 2 * (-1 : ℝ)^(j+1) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => 2 * (-1 : ℝ)^(j+1) * (if j+1 ≤ k then 1 else 0)) n]
    simp only [mul_ite,mul_one,mul_zero, ← sum_filter]
    congr 1; ext j; simp; omega
  have row i : w i * cubeChi n (sets i) x = w i + ∑ j : Fin n,
      (w i * (2 * (-1 : ℝ)^(j.val+1))) * (if j.val+1 ≤ count i then 1 else 0) := by
    have le : count i ≤ n := (card_le_card (filter_subset _ (sets i))).trans
      (by simpa using (sets i).card_le_univ)
    conv_rhs => enter [2,2,j]; rw [mul_assoc]
    rw [← mul_sum,trunc _ le,chi,paritySum]; ring
  simp_rw [row]; rw [sum_add_distrib,Fintype.sum_prod_type]; ring

end MathlibExt.Complexity.ThresholdCircuits
