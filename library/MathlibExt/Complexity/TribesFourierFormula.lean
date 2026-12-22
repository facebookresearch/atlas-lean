/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma independent {s : ℕ} {A : Type*} [Fintype A] (g : Fin s → A → ℝ) :
    (𝔼 x : Fin s → A, ∏ j, g j (x j)) = ∏ j, 𝔼 u, g j u := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    prod_div_distrib,prod_const,card_univ, ← Fintype.prod_sum]

/-- **Fourier coefficients of tribes.** Divide $sw$ input bits into $s$ blocks of width $w$.
Encode true as $-1$. The tribes DNF is true when at least one block is entirely true. Write
$T_j$ for the coordinates of the Fourier character in block $j$, and let $e_j$ be one for
$T_j=\varnothing$ and zero otherwise. Its Fourier coefficient is
$2\prod_j(e_j-(-1)^{|T_j|}/2^w)-\prod_j e_j$, including the constant coefficient.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Fact 4.10 and Proposition 4.14, pp. 96–97, give the tribes acceptance
probability and Fourier coefficients, separating the empty frequency from frequencies meeting
a positive number of blocks. The single block-product formulation with its endpoint
conventions is proved here. -/
theorem tribes_fourier_coefficient (s w : ℕ) (T : Fin s → Finset (Fin w)) :
    let tribes := fun x : Fin s → BoolCube w =>
      if ∃ j, x j = (fun _ => false) then (-1 : ℝ) else 1
    (𝔼 x : Fin s → BoolCube w, tribes x * ∏ j, cubeChi w (T j) (x j)) =
      2 * (∏ j, ((if T j = ∅ then (1 : ℝ) else 0) - (-1)^(T j).card / 2^w)) -
        ∏ j, (if T j = ∅ then (1 : ℝ) else 0) := by
  classical
  intro tribes
  let zero : BoolCube w := fun _ => false
  let fail (u : BoolCube w) : ℝ := if u = zero then 0 else 1
  have product (x : Fin s → BoolCube w) : tribes x = 2 * (∏ j, fail (x j)) - 1 := by
    by_cases h : ∃ j, x j = zero
    · obtain ⟨j,hj⟩ := h
      rw [prod_eq_zero (mem_univ j) (show fail (x j) = 0 by simp [fail,hj])]
      simp [tribes, show ∃ i, x i = fun _ => false from ⟨j,hj⟩]
    · simp [tribes,fail,zero] at h ⊢; norm_num [h]
  have char (S : Finset (Fin w)) : (𝔼 u, cubeChi w S u) = if S = ∅ then 1 else 0 := by
    rw [Fintype.expect_eq_sum_div_card,sum_cubeChi_eq_ite]
    change _ / (Fintype.card (Fin w → Bool) : ℝ) = _
    by_cases e : S = ∅ <;> simp [e]
  have avg (S : Finset (Fin w)) : (𝔼 u, fail u * cubeChi w S u) =
      (if S = ∅ then 1 else 0) - (-1)^S.card / 2^w := by
    have e (u) : fail u * cubeChi w S u = cubeChi w S u -
        (if u = zero then cubeChi w S zero else 0) := by by_cases h : u = zero <;> simp [fail,h]
    simp_rw [e]; rw [expect_sub_distrib,char,Fintype.expect_eq_sum_div_card]
    simp [zero,cubeChi,BoolCube]
  have point (x) : tribes x * (∏ j, cubeChi w (T j) (x j)) =
      2 * (∏ j, fail (x j) * cubeChi w (T j) (x j)) - ∏ j, cubeChi w (T j) (x j) := by
    rw [product,prod_mul_distrib]; ring
  simp_rw [point,expect_sub_distrib, ← mul_expect]
  rw [independent (fun j u => fail u * cubeChi w (T j) u), independent (fun j => cubeChi w (T j))]
  simp_rw [avg,char]

end BooleanCube
