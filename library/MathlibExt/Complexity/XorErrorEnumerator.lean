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

private lemma select_character {n m : ℕ} (A : Fin m → Finset (Fin n)) (D : Finset (Fin m))
    (x : BoolCube n) : (∏ j ∈ D, cubeChi n (A j) x) =
      cubeChi n (univ.filter fun i => Odd ((D.filter fun j => i ∈ A j).card)) x := by
  have rep (J : Finset (Fin n)) : cubeChi n J x = ∏ i, if i ∈ J then cubeVal (x i) else 1 := by
    rw [← prod_filter]; simp [cubeChi]
  simp_rw [rep]; rw [prod_comm]; apply prod_congr rfl; intro i _
  rw [← prod_filter,prod_const]; simp only [mem_filter,mem_univ,true_and]
  have pm : ∀ (r : ℕ), cubeVal (x i)^r = if Odd r then cubeVal (x i) else 1 := by
    intro r; rcases Nat.even_or_odd r with ⟨k,h⟩|⟨k,h⟩
    · simp [h,pow_add, ← mul_pow]
    · simp [h,pow_succ,pow_mul,cubeVal_mul_self,sq]
  exact pm _

/-- **Generating polynomial for the number of failed XOR checks.**
Take $m$ parity checks on $n$ independent uniform signs, each with a prescribed sign.
Checks may repeat and empty scopes are allowed. For a real $z$, the mean of $z^e$, where
$e$ is the number of failed checks, equals the following sum. Keep just the check subsets
$D$ in which every variable occurs evenly. Each contributes its product of required signs
times $((1-z)/2)^{|D|}((1+z)/2)^{\max\{m-|D|,0\}}$. At $z=0$ this gives the exact
probability that the assignment satisfies every equation, including inconsistent systems.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, §1.3, pp. 24–25, gives parity orthogonality; Definition 7.26 and Example
7.32, pp. 186–188, describe satisfaction values and ternary XOR constraints. The
generating-polynomial identity for arbitrary scopes, repeated checks and empty scopes is
proved here. -/
theorem xor_error_enumerator {n m : ℕ} (A : Fin m → Finset (Fin n)) (b : Fin m → Bool) (z : ℝ) :
    let fails := fun x : BoolCube n => (univ.filter fun j => cubeChi n (A j) x ≠ cubeVal (b j)).card
    let deps := univ.filter fun D : Finset (Fin m) => ∀ i, Even ((D.filter fun j => i ∈ A j).card)
    (𝔼 x, z^(fails x)) = ∑ D ∈ deps, ((1-z)/2)^D.card * ((1+z)/2)^(m-D.card) *
      ∏ j ∈ D, cubeVal (b j) := by
  classical
  intro fails deps
  let u := (1-z)/2; let v := (1+z)/2
  have bit j x : (if cubeChi n (A j) x ≠ cubeVal (b j) then z else 1) =
      (u*cubeVal (b j)*cubeChi n (A j) x + v) := by
    rcases cubeChi_eq_one_or_neg_one (A j) x with h|h <;> cases s : b j <;>
      norm_num [u,v,h,s] <;> ring
  have gen x : z^(fails x) = ∑ D : Finset (Fin m),
      (u^D.card*v^(m-D.card)*(∏ j ∈ D,cubeVal (b j))) * ∏ j ∈ D, cubeChi n (A j) x := by
    change z^(univ.filter _).card = _; rw [← prod_const,prod_filter]; simp_rw [bit]
    rw [Fintype.prod_add]; apply sum_congr rfl; intro D _
    simp [prod_mul_distrib,card_compl]; ring
  have moment D : (𝔼 x, ∏ j ∈ D, cubeChi n (A j) x) = if D ∈ deps then 1 else 0 := by
    simp_rw [select_character]; rw [Fintype.expect_eq_sum_div_card,sum_cubeChi_eq_ite]
    by_cases h : D ∈ deps
    · have zero : (univ.filter fun i => Odd ((D.filter fun j => i ∈ A j).card))=∅ := by
        apply filter_eq_empty_iff.mpr; intro i _
        exact Nat.not_odd_iff_even.mpr ((mem_filter.mp h).2 i)
      simp [zero,h,BoolCube]
    · have ne : (univ.filter fun i => Odd ((D.filter fun j => i ∈ A j).card))≠∅ := by
        intro emp; apply h; apply mem_filter.mpr; refine ⟨mem_univ _,fun i => ?_⟩
        exact Nat.not_odd_iff_even.mp (filter_eq_empty_iff.mp emp (mem_univ i))
      simp [ne,h]
  simp_rw [gen,expect_sum_comm, ← mul_expect,moment]; rw [sum_filter]; apply sum_congr rfl
  intro D _; by_cases h : D ∈ deps <;> simp_all [deps,u,v]

end BooleanCube
