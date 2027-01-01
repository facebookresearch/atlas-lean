/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset

private lemma expandChar {I : Type*} [DecidableEq I] (T R : Finset I) :
    (∏ i∈T,if i∈R then (-1:ℤ) else 1)=∑ S∈R.powerset,if S⊆T then (-2:ℤ)^S.card else 0 := by
  classical
  have exp := prod_one_add (f := fun i => if i∈R then (-2:ℤ) else 0) T
  have term S : (∏ i∈S,if i∈R then (-2:ℤ) else 0)=if S⊆R then (-2:ℤ)^S.card else 0 := by
    rw [prod_ite_zero,prod_const]; rfl
  simp_rw [term] at exp
  have bit i : (1:ℤ)+(if i∈R then -2 else 0)=(if i∈R then -1 else 1) := by split_ifs <;> norm_num
  simp_rw [bit] at exp; rw [exp,← sum_filter,← sum_filter]; apply sum_congr _ (fun _ _ => rfl)
  ext S; simp [and_comm]

/-- **Clearing Walsh denominators forces powers of two into high-degree monomial coefficients.**
Encode an input by the set $R$ of negative signs. Suppose an integer table has a Walsh
expansion with all coefficients in $2^{-k}\mathbb Z$. It has integer subset-monomial
coefficients $b_S$ with $2^{|S|-k}\mid b_S$ whenever $|S|>k$. Reducing modulo two
therefore represents the parity of the table using degree at most $k$. For a zero-one
table this represents the Boolean function itself.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 6.12(b), p. 165, which asks for binary degree at most k for an
indicator with 2^(−k)-granular Walsh coefficients. A divisibility formula for the integer
subset-monomial coefficients of any integer table given its signed character expansion is proved
here, with reduction modulo two giving the degree conclusion. -/
theorem granular_walsh_binary_degree {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ)
    (f a : Finset I → ℤ)
    (walsh : ∀ R, (2 : ℤ) ^ k * f R = ∑ T, a T * ∏ i ∈ T, if i ∈ R then (-1 : ℤ) else 1) :
    ∃ b : Finset I → ℤ, (∀ R, f R=∑ S∈R.powerset,b S) ∧
      (∀ S, k<S.card → (2:ℤ)^(S.card-k) ∣ b S) ∧
      ∀ R,(f R : ZMod 2)=∑ S∈R.powerset,if S.card≤k then (b S : ZMod 2) else 0 := by
  classical
  let g (S : Finset I) := (-2:ℤ)^S.card*∑ T with S⊆T,a T
  have rep R : (2:ℤ)^k*f R=∑ S∈R.powerset,g S := by
    rw [walsh]; simp_rw [expandChar,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro S _
    dsimp only [g]; rw [mul_sum, sum_filter]; apply sum_congr rfl; intro T _; split_ifs <;> ring
  have divides S : (2:ℤ)^k∣g S := by
    refine Finset.strongInductionOn (p := fun S => (2:ℤ)^k ∣ g S) S ?_
    intro S ih
    have all : (2:ℤ)^k∣ ∑ T∈S.powerset,g T := by rw [← rep]; exact dvd_mul_right ..
    have rest : (2:ℤ)^k∣∑ T∈S.powerset.erase S,g T :=
      Finset.dvd_sum fun T ht => ih T (ssubset_of_subset_of_ne
        (mem_powerset.mp (mem_erase.mp ht).2) (mem_erase.mp ht).1)
    rw [← sum_erase_add _ _ (mem_powerset.mpr (Subset.rfl : S⊆S))] at all
    exact (dvd_add_right rest).mp all
  choose b hb using divides
  have repr R : f R=∑ S∈R.powerset,b S := by
    have e := rep R; simp_rw [hb,← mul_sum] at e; exact mul_left_cancel₀ (by positivity) e
  have div S (h : k<S.card) : (2:ℤ)^(S.card-k)∣b S := by
    refine ⟨(-1:ℤ)^S.card * ∑ T with S⊆T,a T,?_⟩
    apply mul_left_cancel₀ (a := (2:ℤ)^k) (by positivity); rw [← hb]; dsimp only [g]
    have power : (2:ℤ)^S.card=2^k*2^(S.card-k) := by rw [← pow_add]; congr 1; omega
    rw [show (-2:ℤ)=(-1)*2 by norm_num,mul_pow,power]
    ring
  refine ⟨b,repr,div,?_⟩; intro R; rw [repr,Int.cast_sum]; apply sum_congr rfl; intro S _
  split_ifs with h
  · rfl
  · obtain ⟨z,hz⟩ := div S (by omega); rw [hz,Int.cast_mul,Int.cast_pow]; norm_num
    simp [show (2:ZMod 2)=0 by decide,show S.card-k≠0 by omega]

end MathlibExt.Complexity
