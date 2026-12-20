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

private lemma mean_parity {m : ℕ} (z : BoolCube m) (J : Finset (Fin m))
    :
    (𝔼 y : BoolCube m, ∏ i, cubeVal (if i ∈ J then z i else y i)) =
      if J=univ then cubeChi m univ z else 0 := by
  let g i (b : Bool) := cubeVal (if i ∈ J then z i else b)
  have prod : (𝔼 y : BoolCube m, ∏ i, g i (y i)) = ∏ i, 𝔼 b, g i b := by
    simp only [Fintype.expect_eq_sum_div_card,BoolCube,Fintype.card_fun,Fintype.card_fin,
      Nat.cast_pow,prod_div_distrib,prod_const,card_univ, ← Fintype.prod_sum]
  rw [prod]; by_cases full : J=univ
  · simp [full,g,cubeChi]
  · obtain ⟨i,_,out⟩ := exists_mem_notMem_of_card_lt_card
      (card_lt_card (ssubset_univ_iff.mpr full))
    rw [ite_eq_right full]; apply prod_eq_zero (mem_univ i)
    rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]; simp [g,out]

/-- **Three parity blocks attain the biased correlation-immunity bound.**
Take three independent blocks of $m>0$ fair signs and accept exactly when their three full
parities agree. The acceptance probability is $1/4$. Fixing arbitrarily chosen positions
to arbitrary signs leaves this probability unchanged whenever fewer than $2m$ bits are
fixed. Fixing two whole blocks to positive signs raises acceptance to $1/2$. Thus this
biased predicate on $3m$ bits has immunity of precisely order $\max\{2m-1,0\}$, where
immunity means that every restriction of at most that many bits preserves the mean.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Example 6.16, pp. 147–148, uses two overlapping parities and gives
acceptance probability $1/4$ and immunity through $2m-1$ fixed bits; Theorem 6.25, p. 151,
gives the ceiling. The equal-block-parity formulation and explicit restriction changing the
probability to $1/2$ are proved here. -/
theorem three_block_parity_immunity (m : ℕ) (hm : 0 < m) :
    let prob := fun (J K L : Finset (Fin m)) (a b c : BoolCube m) =>
      let p := fun (S : Finset (Fin m)) (w y : BoolCube m) =>
        ∏ i, cubeVal (if i ∈ S then w i else y i)
      𝔼 x, 𝔼 y, 𝔼 z, if p J a x = p K b y ∧ p K b y = p L c z then (1:ℝ) else 0
    (∀ J K L a b c, J.card+K.card+L.card < 2*m → prob J K L a b c = 1/4) ∧
      prob univ univ ∅ (fun _ => true) (fun _ => true) (fun _ => true) = 1/2 := by
  classical
  intro prob
  let P (S : Finset (Fin m)) (w y : BoolCube m) := ∏ i, cubeVal (if i ∈ S then w i else y i)
  let M (S : Finset (Fin m)) (w : BoolCube m) := if S=univ then cubeChi m univ w else 0
  have mean S w : (𝔼 y, P S w y) = M S w := mean_parity w S
  have sign S w y : P S w y = 1 ∨ P S w y = -1 :=
    cubeChi_eq_one_or_neg_one univ (fun i => if i ∈ S then w i else y i)
  have eq J K L a b c : prob J K L a b c =
      (1 + M J a*M K b + M K b*M L c + M J a*M L c)/4 := by
    have indicator x y z : (if P J a x=P K b y ∧ P K b y=P L c z then (1:ℝ) else 0) =
        (1 + P J a x*P K b y + P K b y*P L c z + P J a x*P L c z)/4 := by
      rcases sign J a x with u|u <;> rcases sign K b y with v|v <;>
        rcases sign L c z with w|w <;> norm_num [u,v,w]
    change (𝔼 x, 𝔼 y, 𝔼 z, if P J a x=P K b y ∧ P K b y=P L c z then (1:ℝ) else 0) = _
    simp_rw [indicator,div_eq_mul_inv]
    simp only [← expect_mul,expect_add_distrib,Fintype.expect_const,
      ← mul_expect,mean]
  constructor
  · intro J K L a b c small; rw [eq]
    by_cases j : J=univ <;> by_cases k : K=univ <;> by_cases l : L=univ <;>
      simp [M,j,k,l] <;> simp_all only [card_univ,Fintype.card_fin] <;> omega
  · rw [eq]; have e : (∅ : Finset (Fin m)) ≠ univ := by
      intro h; have := congrArg card h; simp at this; omega
    norm_num [M,e,cubeChi]

end BooleanCube
