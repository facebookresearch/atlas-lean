/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ArndtReducedAntiPalindromic
public import MathlibExt.Combinatorics.Enumerative.BlockArndtGeneratingFunction
import Mathlib.Tactic.Ring

/-!
# Generating function of reduced anti-palindromic compositions

The bijection with Arndt compositions preserves the weight and number of parts. The Arndt
condition is exactly the decreasing-block condition for blocks of size two.
-/

namespace MetaMathlibExt

private lemma blockArndtCompositionCount_two :
    blockArndtCompositionCount 2 = arndtCompositionCount (fun _ => True) := by
  funext n m
  unfold blockArndtCompositionCount arndtCompositionCount
  apply congrArg Finset.card
  ext c
  simp only [Finset.mem_filter, and_true]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩)
  · intro h i j hi hij
    exact h i j (by omega) hij
  · intro h i j hi hij
    exact h i j (by omega) hij

/-- **Generating function of reduced anti-palindromic compositions.** Let $b(n, m)$ be the number
of reduced anti-palindromic compositions of $n$ with $m$ parts, and let
$B_p(x, y) = \sum_{n \ge 0} \sum_{m = 0}^{n} b(n, m)\, x^n y^m$ in $\mathbb{Z}[y][[x]]$, where
$x$ marks the weight and $y$ the number of parts. Then
$$B_p(x, y)\,(1 - x - x^2 + x^3 - x^3 y^2) = 1 - x - x^2 + x^3 + xy - x^3 y,$$
that is, $B_p(x, y) = (1 - x - x^2 + x^3 + xy - x^3 y)/(1 - x - x^2 + x^3 - x^3 y^2)$.

Source: Daniel F. Checa and José L. Ramírez, *Arndt Compositions: A Generating Functions
Approach*, INTEGERS 24 (2024), Article A35, Corollary 3 (`integers-2024-A35-cor-3`). -/
public theorem bivariateCountGF_reducedAntiPalindromic :
    bivariateCountGF reducedAntiPalindromicCompositionCount *
        (1 - PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 -
          PowerSeries.C (Polynomial.X ^ 2) * PowerSeries.X ^ 3) =
      1 - PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 +
        PowerSeries.C Polynomial.X * PowerSeries.X -
          PowerSeries.C Polynomial.X * PowerSeries.X ^ 3 := by
  have hcount : reducedAntiPalindromicCompositionCount = blockArndtCompositionCount 2 :=
    (funext fun n ↦ funext fun m ↦
      reducedAntiPalindromicCompositionCount_eq_arndtCompositionCount n m).trans
        blockArndtCompositionCount_two.symm
  rw [hcount]
  have hcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have h02 : Finset.Ioc (0 : ℕ) 2 = {1, 2} := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have h12 : Finset.Ioc (1 : ℕ) 2 = {2} := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_singleton]
    omega
  have h := bivariateCountGF_blockArndt 2 (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, hcc, h02, h12,
    Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), Finset.prod_singleton,
    show Nat.choose 3 2 = 3 by decide, show Nat.choose 2 2 = 1 by decide,
    show Nat.choose 1 2 = 0 by decide, pow_zero, pow_one, map_one, one_mul, zero_add] at h
  convert h using 1 <;> ring

end MetaMathlibExt
