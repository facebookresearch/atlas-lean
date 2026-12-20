/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.TreeChildAsymptoticConstant

/-! Tests for the constant $c_k = 2^{k-1}\sqrt{2}/k!$: the values of $c_4$ and $c_5$, the
identity $(k+1)\,c_{k+1} = 2c_k$ for every natural number $k$, the ratio form of the asymptotic
number of rooted binary phylogenetic trees, and the asymptotic equivalence
$(2\ell-3)!! \sim c_0 (2/e)^{\ell} \ell^{\ell-1}$. -/

namespace DomainsTest.Biology.Phylogenetics.TreeChildAsymptoticConstant

open Domains.Biology.Phylogenetics.TreeChildAsymptoticConstant
open MathlibExt.Biology.Phylogenetics.TreeCount (RootedBinaryTree nat_card_rootedBinaryTree)
open Filter Topology Asymptotics
open scoped Nat

/-- $c_4 = \sqrt{2}/3$. -/
example : treeChildAsymptoticConstant 4 = Real.sqrt 2 / 3 := by
  norm_num [treeChildAsymptoticConstant, Nat.factorial]
  ring

/-- $c_5 = 2\sqrt{2}/15$. -/
example : treeChildAsymptoticConstant 5 = 2 * Real.sqrt 2 / 15 := by
  norm_num [treeChildAsymptoticConstant, Nat.factorial]
  ring

/-- For every natural number $k$, $(k+1)\,c_{k+1} = 2c_k$. -/
example (k : ℕ) :
    treeChildAsymptoticConstant (k + 1) * (k + 1) = 2 * treeChildAsymptoticConstant k := by
  have hk : ((k + 1).factorial : ℝ) = (k + 1) * k.factorial := by
    push_cast [Nat.factorial_succ]
    ring
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  simp only [treeChildAsymptoticConstant, hk, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_right]
  rw [zpow_sub₀ (two_ne_zero' ℝ), zpow_one, zpow_natCast]
  field_simp

/-- The number of rooted binary phylogenetic trees on the labels $1, \dots, \ell$, divided by
$c_0 (2/e)^{\ell} \ell^{\ell-1}$, tends to $1$ as $\ell \to \infty$. -/
example : Tendsto (fun ℓ : ℕ => (Nat.card (RootedBinaryTree (Finset.Icc 1 ℓ)) : ℝ) /
    (treeChildAsymptoticConstant 0 * (2 / Real.exp 1) ^ ℓ * (ℓ : ℝ) ^ (ℓ - 1))) atTop (𝓝 1) := by
  have hz : ∀ᶠ ℓ : ℕ in atTop,
      treeChildAsymptoticConstant 0 * (2 / Real.exp 1) ^ ℓ * (ℓ : ℝ) ^ (ℓ - 1) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    have hc : 0 < treeChildAsymptoticConstant 0 := by
      rw [treeChildAsymptoticConstant_values.1]
      positivity
    positivity
  exact (isEquivalent_iff_tendsto_one hz).1 card_rootedBinaryTree_isEquivalent

/-- $(2\ell-3)!! \sim c_0 (2/e)^{\ell} \ell^{\ell-1}$ as $\ell \to \infty$, where
$c_0 = \sqrt{2}/2$. -/
example : (fun ℓ : ℕ => ((2 * ℓ - 3)‼ : ℝ)) ~[atTop]
    fun ℓ => treeChildAsymptoticConstant 0 * (2 / Real.exp 1) ^ ℓ * (ℓ : ℝ) ^ (ℓ - 1) := by
  refine card_rootedBinaryTree_isEquivalent.congr_left ?_
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  rw [nat_card_rootedBinaryTree _ (Finset.nonempty_Icc.2 hℓ), Nat.card_Icc, Nat.add_sub_cancel]

end DomainsTest.Biology.Phylogenetics.TreeChildAsymptoticConstant
