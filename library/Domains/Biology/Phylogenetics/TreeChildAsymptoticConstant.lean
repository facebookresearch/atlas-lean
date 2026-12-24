/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Finset.Nat
import Domains.Biology.PopulationGenetics.Coalescent.LodgepoleHistories

/-!
# The closed-form constant of the asymptotic count of tree-child networks

Fuchs, Huang and Yu show that, for a fixed number $k$ of reticulation vertices, the numbers of
tree-child and of normal networks with $\ell$ labelled leaves are asymptotic to
$c_k (2/e)^{\ell} \ell^{\ell+2k-1}$ as $\ell \to \infty$, with the closed-form constant
$c_k = 2^{k-1}\sqrt{2}/k!$.
This module defines $c_k$, computes its first four values, and proves the case $k = 0$ for
rooted binary phylogenetic trees. The statement for every $k$, about the networks of
`Domains.Biology.Phylogenetics.FewReticulationNetworkCounts`, is in
`WantedExt.Biology.Phylogenetics.TreeChildAsymptoticConstantWanted`.

## Main declarations

* `treeChildAsymptoticConstant`: the constant $c_k = 2^{k-1}\sqrt{2}/k!$;
* `treeChildAsymptoticConstant_values`: $c_0 = \sqrt{2}/2$, $c_1 = c_2 = \sqrt{2}$ and
  $c_3 = 2\sqrt{2}/3$;
* `card_rootedBinaryTree_isEquivalent`: the number of rooted binary phylogenetic trees with
  $\ell$ labelled leaves is asymptotic to $c_0 (2/e)^{\ell} \ell^{\ell-1}$.

## References

* [M. Fuchs, E.-Y. Huang and G.-R. Yu, *Counting phylogenetic networks with few reticulation
  vertices: a second approach* (Section 1, Theorem 1 and Corollary 2)][fuchs2022second]
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.TreeChildAsymptoticConstant

open Filter Asymptotics
open scoped Nat
open MathlibExt.Biology.Phylogenetics.TreeCount (RootedBinaryTree nat_card_rootedBinaryTree)

/-- **The closed-form constant $c_k = 2^{k-1}\sqrt{2}/k!$.** For a natural number $k$, $c_k$ is
the real number $2^{k-1}\sqrt{2}/k!$, where $k!$ is the factorial of $k$ and, for $k = 0$, the
power $2^{k-1}$ is $2^{-1} = 1/2$.

Source: [M. Fuchs, E.-Y. Huang and G.-R. Yu, *Counting phylogenetic networks with few
reticulation vertices: a second approach* (Theorem 1, p. 2)][fuchs2022second]. -/
noncomputable def treeChildAsymptoticConstant (k : ℕ) : ℝ :=
  2 ^ ((k : ℤ) - 1) * Real.sqrt 2 / k.factorial

/-- **The constants $c_0$, $c_1$, $c_2$ and $c_3$.** The constants $c_k = 2^{k-1}\sqrt{2}/k!$,
for natural numbers $k$, take the values $c_0 = \sqrt{2}/2$, $c_1 = \sqrt{2}$, $c_2 = \sqrt{2}$
and $c_3 = 2\sqrt{2}/3$.

Source: derived here, for the constants of [M. Fuchs, E.-Y. Huang and G.-R. Yu, *Counting
phylogenetic networks with few reticulation vertices: a second approach* (Theorem 1,
p. 2)][fuchs2022second], whose Section 1 (p. 2) lists the same four values as the ones known
before. -/
theorem treeChildAsymptoticConstant_values :
    treeChildAsymptoticConstant 0 = Real.sqrt 2 / 2 ∧ treeChildAsymptoticConstant 1 = Real.sqrt 2 ∧
      treeChildAsymptoticConstant 2 = Real.sqrt 2 ∧
        treeChildAsymptoticConstant 3 = 2 * Real.sqrt 2 / 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [treeChildAsymptoticConstant, Nat.factorial, zpow_neg_one] <;> ring

/-- **Asymptotic number of rooted binary phylogenetic trees.** For a natural number $\ell$, let
$t_\ell$ be the number of rooted binary phylogenetic trees whose $\ell$ leaves are labelled
bijectively by $1, \dots, \ell$: rooted trees in which every vertex that is not a leaf has
exactly two children, the two children unordered, counted up to isomorphisms that preserve the
root and the labels. Let $c_0 = 2^{-1}\sqrt{2} = \sqrt{2}/2$ and let $e$ be Euler's number.
Then, as $\ell \to \infty$,
$$t_\ell \sim c_0 \Bigl(\frac{2}{e}\Bigr)^{\ell} \ell^{\ell-1},$$
where $a_\ell \sim b_\ell$ means that $a_\ell / b_\ell \to 1$.

Source: the case $k = 0$ of [M. Fuchs, E.-Y. Huang and G.-R. Yu, *Counting phylogenetic
networks with few reticulation vertices: a second approach* (Theorem 1, p. 2)][fuchs2022second],
which states that case for tree-child networks without reticulation vertices and identifies
these networks with the rooted binary phylogenetic trees (Section 1, p. 2). -/
theorem card_rootedBinaryTree_isEquivalent :
    (fun ℓ : ℕ => (Nat.card (RootedBinaryTree (Finset.Icc 1 ℓ)) : ℝ)) ~[atTop]
      fun ℓ => treeChildAsymptoticConstant 0 * (2 / Real.exp 1) ^ ℓ * (ℓ : ℝ) ^ (ℓ - 1) := by
  -- `(2 n + 1)‼ ∼ √2 (2 (n + 1) / e) ^ (n + 1)`, read at `n = ℓ - 1`
  have hodd :=
    (MathlibExt.Biology.PopulationGenetics.CoalescentHistories.lodgepole_coalescent_histories
      |>.2.2.2.2.1).comp_tendsto (tendsto_sub_atTop_nat 1)
  -- `2 ℓ - 1 ∼ 2 ℓ`
  have hlin : (fun ℓ : ℕ => 2 * (ℓ : ℝ) - 1) ~[atTop] fun ℓ => 2 * (ℓ : ℝ) := by
    refine IsEquivalent.refl.sub_isLittleO ((isLittleO_one_left_iff ℝ).2 ?_)
    refine tendsto_norm_atTop_atTop.comp ?_
    exact tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  refine ((hodd.div hlin).congr_left ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    have hcard : Nat.card (RootedBinaryTree (Finset.Icc 1 (m + 1))) = (2 * m - 1)‼ := by
      rw [nat_card_rootedBinaryTree _ (Finset.nonempty_Icc.2 (by omega)), Nat.card_Icc,
        show 2 * (m + 1 + 1 - 1) - 3 = 2 * m - 1 by omega]
    have hodd' : (2 * m + 1)‼ = (2 * m + 1) * (2 * m - 1)‼ := Nat.doubleFactorial_add_one _
    have hpos : (2 * ((m + 1 : ℕ) : ℝ) - 1) ≠ 0 := by
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      push_cast
      exact (by linarith : (0 : ℝ) < 2 * ((m : ℝ) + 1) - 1).ne'
    simp only [Function.comp_apply, Pi.div_apply, Nat.add_sub_cancel, hcard]
    rw [div_eq_iff hpos, hodd']
    push_cast
    ring
  · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    simp only [Function.comp_apply, Pi.div_apply, Nat.add_sub_cancel, treeChildAsymptoticConstant,
      Nat.factorial_zero, Nat.cast_one, Nat.cast_add, CharP.cast_eq_zero, zero_sub, zpow_neg_one]
    rw [div_pow, div_pow, mul_pow, pow_succ (((m : ℝ) + 1)) m]
    field_simp

end Domains.Biology.Phylogenetics.TreeChildAsymptoticConstant
