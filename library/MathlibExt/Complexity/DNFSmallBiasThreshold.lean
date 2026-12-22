/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma restricted_sign {n : ℕ} (mask A : Finset (Fin n)) (x z : BoolCube n) :
    cubeChi n (mask ∩ A) z * cubeChi n (mask ∩ A) x =
      ∏ i ∈ A.filter (fun i => x i ≠ z i), (if i ∈ mask then (-1:ℝ) else 1) := by
  classical
  rw [cubeChi,cubeChi, ← prod_mul_distrib,prod_filter]
  have eq : mask ∩ A = A.filter (· ∈ mask) := by ext; simp [and_comm]
  rw [eq,prod_filter]; apply prod_congr rfl; intro i _
  cases a : x i <;> cases b : z i <;> by_cases c : i ∈ mask <;> norm_num [a,b,c]

/-- **A threshold of signed parities for a DNF from one small-bias mask family.**
Consider $s$ conjunctions on $n$ bits. A term specifies a coordinate set and a required bit
at every position in it. Take a nonempty finite family of masks such that for every nonempty
coordinate set the mean sign of its intersection parity has magnitude at most $\eta\ge0$.
If $s\eta<1/2$, the following threshold computes their disjunction exactly. For every term
and mask, take the input parity on their intersection, signed by the required pattern there.
Sum the within-term mean scores and compare with $1/2$. For every input $x$, the sum of the
scores differs from the number of terms that $x$ satisfies by at most $s\eta$; in particular,
the sum exceeds $1/2$ exactly when some term is satisfied. Thus the circuit uses at most one
parity occurrence per term and mask. Empty terms match every input; an empty DNF is false.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 5.13, p. 135, asks for a sparse polynomial threshold representation
of a size-$s$ DNF and points to the approximation in Theorem 5.12, p. 117. The signed-parity
compilation and quantitative guarantee with a supplied small-bias sampler are proved here. -/
theorem dnf_small_bias_threshold {n s : ℕ} {R : Type*} [Fintype R] [Nonempty R]
    (mask : R → Finset (Fin n)) (A : Fin s → Finset (Fin n)) (z : Fin s → BoolCube n)
    (η : ℝ) (hp : 0 ≤ η) (small : s * η < 1 / 2)
    (bias : ∀ D : Finset (Fin n), D.Nonempty →
      |𝔼 r, ∏ i ∈ D, (if i ∈ mask r then (-1:ℝ) else 1)| ≤ η) (x : BoolCube n) :
    let score j := 𝔼 r, cubeChi n (mask r ∩ A j) (z j) * cubeChi n (mask r ∩ A j) x
    let hits := univ.filter fun j => ∀ i ∈ A j, x i = z j i
    |(∑ j, score j) - hits.card| ≤ s*η ∧ (1/2 < ∑ j, score j ↔ hits.Nonempty) := by
  classical
  intro score hits
  have one j : |score j - (if j ∈ hits then 1 else 0)| ≤ η := by
    let D := (A j).filter fun i => x i ≠ z j i
    have form : score j = 𝔼 r, ∏ i ∈ D, (if i ∈ mask r then (-1:ℝ) else 1) := by
      dsimp only [score]; simp_rw [restricted_sign]; rfl
    by_cases yes : j ∈ hits
    · have empty : D=∅ := filter_eq_empty_iff.mpr fun i hi no => no ((mem_filter.mp yes).2 i hi)
      simpa [yes,form,empty] using hp
    · have non : D.Nonempty := by
        have miss : ¬∀ i ∈ A j, x i=z j i := fun h => yes (mem_filter.mpr ⟨mem_univ _,h⟩)
        push Not at miss; obtain ⟨i,hi,ne⟩ := miss; exact ⟨i,mem_filter.mpr ⟨hi,ne⟩⟩
      simpa [yes,form] using bias D non
  have h := (abs_sum_le_sum_abs (fun j : Fin s => score j - (if j ∈ hits then 1 else 0)) univ).trans
    (sum_le_sum (fun j _ => one j))
  simp only [sum_sub_distrib,sum_boole,filter_mem_eq_inter,univ_inter,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  refine ⟨h,?_⟩; rw [abs_le] at h
  by_cases yes : hits.Nonempty
  · have p : 1 ≤ (hits.card:ℝ) := by exact_mod_cast card_pos.mpr yes
    simp [yes]; linarith
  · have emp : hits = ∅ := not_nonempty_iff_eq_empty.mp yes
    simp [emp] at h ⊢; linarith

end BooleanCube
