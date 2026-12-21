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
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma factor {s : ℕ} {D : Type*} [Fintype D] (g : Fin s → D → ℝ) :
    (𝔼 x : Fin s → D, ∏ j, g j (x j)) = ∏ j, 𝔼 a, g j a := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    prod_div_distrib,prod_const,card_univ, ← Fintype.prod_sum]

/-- **Spectral norm of a read-once disjunction of equal-width terms.**
Split the bits into $s$ disjoint blocks of $w$ bits. In each block fix any one satisfying
pattern. Return $-1$ if at least one block matches its pattern and $+1$ otherwise. For
$q=1-2^{-w}$ the sum of the absolute values of all uniform Fourier coefficients is
$|2q^s-1|+2(2q)^s-2q^s$. The formula allows no terms or zero-width terms; in particular
for $w=2$ the growing term is $2(3/2)^s$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Proposition 4.14, p. 97, gives the Fourier coefficients of tribes. Exercise
4.8, p. 108, asks for the exact spectral one-norm of a read-once equal-width DNF. The
displayed closed form for arbitrary satisfying block patterns is proved here. -/
theorem read_once_dnf_spectral_norm (s w : ℕ) (z : Fin s → BoolCube w) :
    let f := fun x : Fin s → BoolCube w => if ∃ j, x j = z j then (-1:ℝ) else 1
    let q := 1 - 1 / (2:ℝ)^w
    (∑ T : Fin s → Finset (Fin w), |𝔼 x, f x * ∏ j, cubeChi w (T j) (x j)|) =
      |2*q^s-1| + 2*(2*q)^s - 2*q^s := by
  classical
  intro f q
  let N : ℝ := 2^w
  have npos : 0 < N := by dsimp [N]; positivity
  have qpos : 0 ≤ q := by
    dsimp [q]; exact sub_nonneg.mpr (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  let g (j : Fin s) (a : BoolCube w) : ℝ := if a=z j then 0 else 1
  let c (j : Fin s) (S : Finset (Fin w)) := 𝔼 a, g j a * cubeChi w S a
  have charmean S : (𝔼 a, cubeChi w S a) = if S=∅ then 1 else 0 := by
    rw [Fintype.expect_eq_sum_div_card,sum_cubeChi_eq_ite]; by_cases h : S=∅ <;> simp [h,BoolCube]
  have localc j S : c j S = (if S=∅ then 1 else 0) - cubeChi w S (z j)/N := by
    have split a : g j a * cubeChi w S a =
        cubeChi w S a - (if a=z j then cubeChi w S a else 0) := by
      by_cases e : a=z j <;> simp [g,e]
    dsimp only [c]; simp_rw [split]; rw [expect_sub_distrib,charmean,Fintype.expect_eq_sum_div_card]
    simp [BoolCube,N]
  have cz j : c j ∅ = q := by simp [localc,q,N]
  have mag j S : |c j S| = if S=∅ then q else 1/N := by
    by_cases emp : S=∅
    · simp [emp,cz,abs_of_nonneg qpos]
    · rcases cubeChi_eq_one_or_neg_one S (z j) with h|h <;>
        simp [localc,emp,h,abs_div,abs_of_pos npos]
  have total j : ∑ S, |c j S| = 2*q := by
    simp_rw [mag]; rw [show (∑ S : Finset (Fin w), if S=∅ then q else 1/N) =
      ∑ S : Finset (Fin w), (1/N + (if S=∅ then q-1/N else 0)) from sum_congr rfl fun i _ => by
        by_cases e : i=∅ <;> simp [e]]
    simp [sum_add_distrib,q,N]; ring
  have repr x : f x = 2*(∏ j, g j (x j))-1 := by
    by_cases yes : ∃ j, x j = z j
    · obtain ⟨j,h⟩ := yes; simp [f,show ∃ k, x k = z k from ⟨j,h⟩,
          prod_eq_zero (f := fun k => g k (x k)) (mem_univ j) (show g j (x j)=0 by simp [g,h])]
    · norm_num [f,g,show ∀ j, x j ≠ z j from not_exists.mp yes]
  let empty : Fin s → Finset (Fin w) := fun _ => ∅
  have delta T : (∏ j : Fin s, if T j = (∅ : Finset (Fin w)) then (1:ℝ) else 0) =
      if T=empty then 1 else 0 := by
    by_cases e : T=empty
    · simp [e,empty]
    · obtain ⟨j,h⟩ := Function.ne_iff.mp e
      rw [ite_eq_right e]; apply prod_eq_zero (mem_univ j); exact ite_eq_right h
  have spec T : (𝔼 x, f x * ∏ j, cubeChi w (T j) (x j)) =
      2*∏ j, c j (T j) - (if T=empty then 1 else 0) := by
    simp_rw [repr,sub_mul,one_mul,mul_assoc, ← prod_mul_distrib]
    rw [expect_sub_distrib, ← mul_expect,factor (fun j a => g j a * cubeChi w (T j) a),
      factor (fun j a => cubeChi w (T j) a)]; simp_rw [charmean]; rw [delta]
  have fix T : |𝔼 x, f x * ∏ j, cubeChi w (T j) (x j)| = 2*(∏ j, |c j (T j)|) +
      (if T=empty then |2*q^s-1|-2*q^s else 0) := by
    rw [spec]; by_cases e : T=empty
    · simp [e,empty,cz,abs_of_nonneg qpos]
    · simp [e,abs_mul,abs_prod]
  simp_rw [fix]; rw [sum_add_distrib, ← mul_sum, ← Fintype.prod_sum (fun j S => |c j S|)];
  simp [total]; ring

end BooleanCube
