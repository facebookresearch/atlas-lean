/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

/-!
# Fourth-moment contraction for a centered symmetric quadratic form

An exchangeable fourth-moment tensor is expressed using Kronecker deltas.
Contracting it against a symmetric matrix with zero row sums leaves only
the three pair-pair contractions and the all-equal contraction.
-/

@[expose] public section

noncomputable section


namespace MathlibExt.Probability.Statistics.ExchangeableQuadraticForm

variable {α : Type*} [Fintype α]

open Classical in
private def kd (i j : α) : ℝ := if i = j then 1 else 0

open Classical in
/-- The symmetric fourth-moment tensor with values `m4`, `m31`, `m22`,
`m211`, and `m1111` for the five equality patterns of four indices. -/
def fourthMomentKernel (m4 m31 m22 m211 m1111 : ℝ) (i j k l : α) : ℝ :=
  m1111 + (m211 - m1111) *
      ((if i = j then 1 else 0) + (if i = k then 1 else 0) + (if i = l then 1 else 0) +
        (if j = k then 1 else 0) + (if j = l then 1 else 0) + (if k = l then 1 else 0)) +
    (m22 - 2 * m211 + m1111) *
      ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
        (if i = k then 1 else 0) * (if j = l then 1 else 0) +
        (if i = l then 1 else 0) * (if j = k then 1 else 0)) +
    (m31 - 3 * m211 + 2 * m1111) *
      ((if i = j then 1 else 0) * (if i = k then 1 else 0) +
        (if i = j then 1 else 0) * (if i = l then 1 else 0) +
        (if i = k then 1 else 0) * (if i = l then 1 else 0) +
        (if j = k then 1 else 0) * (if j = l then 1 else 0)) +
    (m4 - 4 * m31 - 3 * m22 + 12 * m211 - 6 * m1111) *
      ((if i = j then 1 else 0) * (if i = k then 1 else 0) * (if i = l then 1 else 0))

private def contract (A : α → α → ℝ) (K : α → α → α → α → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, A i j * A k l * K i j k l

private lemma contract_add (A : α → α → ℝ) (K L : α → α → α → α → ℝ) :
    contract A (fun i j k l => K i j k l + L i j k l) = contract A K + contract A L := by
  classical
  simp only [contract, mul_add, Finset.sum_add_distrib]

private lemma contract_const_mul (A : α → α → ℝ) (a : ℝ)
    (K : α → α → α → α → ℝ) :
    contract A (fun i j k l => a * K i j k l) = a * contract A K := by
  classical
  have heq (i j k l) : A i j * A k l * (a * K i j k l) =
      a * (A i j * A k l * K i j k l) := by ring
  simp only [contract, heq, ← Finset.mul_sum]

private lemma col_zero (A : α → α → ℝ) (hsymm : ∀ i j, A i j = A j i)
    (hrow : ∀ i, ∑ j, A i j = 0) (j : α) : ∑ i, A i j = 0 := by
  classical
  simpa only [hsymm] using hrow j

private lemma contract_const (A : α → α → ℝ) (hrow : ∀ i, ∑ j, A i j = 0) (a : ℝ) :
    contract A (fun _ _ _ _ => a) = 0 := by
  classical
  simp only [contract, ← Finset.sum_mul, ← Finset.mul_sum, hrow, mul_zero,
    zero_mul, Finset.sum_const_zero]

private lemma single12 (A : α → α → ℝ) (hrow : ∀ i, ∑ j, A i j = 0) :
    contract A (fun i j _ _ => kd i j) = 0 := by
  classical
  simp [contract, kd, mul_ite, ← Finset.mul_sum, hrow]

private lemma single13 (A : α → α → ℝ) (hrow : ∀ i, ∑ j, A i j = 0) :
    contract A (fun i _ k _ => kd i k) = 0 := by
  classical
  simp [contract, kd, mul_ite, ← Finset.mul_sum, hrow]

private lemma single14 (A : α → α → ℝ) (hsymm : ∀ i j, A i j = A j i)
    (hrow : ∀ i, ∑ j, A i j = 0) :
    contract A (fun i _ _ l => kd i l) = 0 := by
  classical
  simp [contract, kd, mul_ite, ← Finset.mul_sum,
    col_zero A hsymm hrow]

private lemma single23 (A : α → α → ℝ) (hrow : ∀ i, ∑ j, A i j = 0) :
    contract A (fun _ j k _ => kd j k) = 0 := by
  classical
  simp [contract, kd, mul_ite, ← Finset.mul_sum, hrow]

private lemma single24 (A : α → α → ℝ) (hsymm : ∀ i j, A i j = A j i)
    (hrow : ∀ i, ∑ j, A i j = 0) :
    contract A (fun _ j _ l => kd j l) = 0 := by
  classical
  simp [contract, kd, mul_ite, ← Finset.mul_sum,
    col_zero A hsymm hrow]

private lemma single34 (A : α → α → ℝ) (hrow : ∀ i, ∑ j, A i j = 0) :
    contract A (fun _ _ k l => kd k l) = 0 := by
  classical
  suffices h : (∑ i, ∑ j, A i j * ∑ k, A k k) = 0 by
    simpa [contract, kd, mul_ite, ← Finset.mul_sum] using h
  simp only [← Finset.sum_mul, hrow, zero_mul, Finset.sum_const_zero]

private lemma pair12_34 (A : α → α → ℝ) :
    contract A (fun i j k l => kd i j * kd k l) = (∑ i, A i i) ^ 2 := by
  classical
  simp [contract, kd, mul_ite, sq, Finset.sum_mul_sum]

private lemma pair13_24 (A : α → α → ℝ) :
    contract A (fun i j k l => kd i k * kd j l) = ∑ i, ∑ j, (A i j) ^ 2 := by
  classical
  simp [contract, kd, mul_ite, sq]

private lemma pair14_23 (A : α → α → ℝ) (hsymm : ∀ i j, A i j = A j i) :
    contract A (fun i j k l => kd i l * kd j k) = ∑ i, ∑ j, (A i j) ^ 2 := by
  classical
  simp [contract, kd, mul_ite, sq, hsymm]

private lemma triple123 (A : α → α → ℝ) (hrow : ∀ i, ∑ j, A i j = 0) :
    contract A (fun i j k _ => kd i j * kd i k) = 0 := by
  classical
  simp [contract, kd, mul_ite, ← Finset.mul_sum, hrow]

private lemma triple124 (A : α → α → ℝ) (hsymm : ∀ i j, A i j = A j i)
    (hrow : ∀ i, ∑ j, A i j = 0) :
    contract A (fun i j _ l => kd i j * kd i l) = 0 := by
  classical
  suffices h : (∑ i, ∑ k, A i i * A k i) = 0 by
    simpa [contract, kd, mul_ite] using h
  simp only [← Finset.mul_sum, col_zero A hsymm hrow, mul_zero, Finset.sum_const_zero]

private lemma triple134 (A : α → α → ℝ) (hrow : ∀ i, ∑ j, A i j = 0) :
    contract A (fun i _ k l => kd i k * kd i l) = 0 := by
  classical
  simp [contract, kd, mul_ite, ← Finset.sum_mul, hrow]

private lemma triple234 (A : α → α → ℝ) (hsymm : ∀ i j, A i j = A j i)
    (hrow : ∀ i, ∑ j, A i j = 0) :
    contract A (fun _ j k l => kd j k * kd j l) = 0 := by
  classical
  suffices h : (∑ i, ∑ j, A i j * A j j) = 0 by
    simpa [contract, kd, mul_ite] using h
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, col_zero A hsymm hrow, zero_mul, Finset.sum_const_zero]

private lemma all_equal (A : α → α → ℝ) :
    contract A (fun i j k l => kd i j * kd i k * kd i l) = ∑ i, (A i i) ^ 2 := by
  classical
  simp [contract, kd, mul_ite, sq]

/-- Contract the exchangeable fourth-moment kernel against a symmetric matrix `A`
with zero row sums. Write `r` for the trace of `A`, `F` for the sum of all its
squared entries, and `D` for the sum of its squared diagonal entries. Then the
contraction is
`D * m4 - 4 * D * m31 + (r^2 + 2 * F - 3 * D) * m22
  + (-2 * r^2 - 4 * F + 12 * D) * m211 + (r^2 + 2 * F - 6 * D) * m1111`. -/
theorem contract_fourthMomentKernel (A : α → α → ℝ) (hsymm : ∀ i j, A i j = A j i)
    (hrow : ∀ i, ∑ j, A i j = 0) (m4 m31 m22 m211 m1111 : ℝ) :
    let r := ∑ i, A i i
    let F := ∑ i, ∑ j, (A i j) ^ 2
    let D := ∑ i, (A i i) ^ 2
    (∑ i, ∑ j, ∑ k, ∑ l,
      A i j * A k l * fourthMomentKernel m4 m31 m22 m211 m1111 i j k l) =
      D * m4 - 4 * D * m31 + (r ^ 2 + 2 * F - 3 * D) * m22 +
        (-2 * r ^ 2 - 4 * F + 12 * D) * m211 + (r ^ 2 + 2 * F - 6 * D) * m1111 := by
  classical
  change contract A (fourthMomentKernel m4 m31 m22 m211 m1111) = _
  unfold fourthMomentKernel
  change contract A (fun i j k l =>
    m1111 + (m211 - m1111) * (kd i j + kd i k + kd i l + kd j k + kd j l + kd k l) +
      (m22 - 2 * m211 + m1111) * (kd i j * kd k l + kd i k * kd j l + kd i l * kd j k) +
      (m31 - 3 * m211 + 2 * m1111) *
        (kd i j * kd i k + kd i j * kd i l + kd i k * kd i l + kd j k * kd j l) +
      (m4 - 4 * m31 - 3 * m22 + 12 * m211 - 6 * m1111) * (kd i j * kd i k * kd i l)) = _
  simp only [contract_add, contract_const_mul, contract_const A hrow,
    single12 A hrow, single13 A hrow, single14 A hsymm hrow, single23 A hrow,
    single24 A hsymm hrow, single34 A hrow, pair12_34, pair13_24,
    pair14_23 A hsymm, triple123 A hrow, triple124 A hsymm hrow,
    triple134 A hrow, triple234 A hsymm hrow, all_equal, mul_zero, add_zero, zero_add]
  ring

/-- Expanding the square of a quadratic form as a contraction against four
coordinates, with the matrix factors and coordinate factors grouped. -/
theorem sq_quadraticForm (A : α → α → ℝ) (z : α → ℝ) :
    (∑ i, ∑ j, A i j * z i * z j) ^ 2 =
      ∑ i, ∑ j, ∑ k, ∑ l, A i j * A k l * (z i * z j * z k * z l) := by
  classical
  have heq (i j k l) : A i j * A k l * (z i * z j * z k * z l) =
      (A i j * z i * z j) * (A k l * z k * z l) := by ring
  simp only [heq, ← Finset.mul_sum, ← Finset.sum_mul, sq]

end MathlibExt.Probability.Statistics.ExchangeableQuadraticForm
