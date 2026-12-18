/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open scoped NNReal symmDiff

private lemma pairChar {n : ℕ} (S T : Finset (Fin n)) (x : BoolCube n) :
    cubeChi n S x * cubeChi n T x = cubeChi n (S ∆ T) x := by
  let I := S ∩ T
  have hs : S \ I = S \ T := by ext; simp [I]
  have ht : T \ I = T \ S := by ext; simp [I]
  have left := prod_sdiff (f := fun i => cubeVal (x i)) (show I ⊆ S from inter_subset_left)
  have right := prod_sdiff (f := fun i => cubeVal (x i)) (show I ⊆ T from inter_subset_right)
  rw [hs] at left
  rw [ht] at right
  have dis : Disjoint (S \ T) (T \ S) := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  unfold cubeChi
  rw [Finset.symmDiff_def, prod_union dis, ← left, ← right]
  have sq := cubeChi_mul_self n I x
  unfold cubeChi at sq
  linear_combination (∏ i ∈ S \ T, cubeVal (x i)) * (∏ i ∈ T \ S, cubeVal (x i)) * sq

/-- **Second moments under small-bias sampling.** Let $\phi$ be a nonnegative unit-mean
density on the uniform Boolean cube with bias at most $\varepsilon\ge0$ on every nonempty
parity. For a real-valued test $f$, the absolute error in the mean of $f^2$ when sampling
from $\phi$ instead of uniformly is at most $\varepsilon(\sum_S|\widehat f(S)|)^2$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §6.4, Corollary 6.39, p. 157. -/
theorem smallBias_second_moment_error {n : ℕ} (φ : BoolCube n → ℝ≥0) (f : BoolCube n → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hn : (𝔼 x, (φ x : ℝ)) = 1)
    (hb : ∀ S : Finset (Fin n), S ≠ ∅ → |boolFourierCoeff n (fun x => (φ x : ℝ)) S| ≤ ε) :
    |(𝔼 x, (φ x : ℝ) * f x ^ 2) - 𝔼 x, f x ^ 2| ≤ ε * (∑ S, |boolFourierCoeff n f S|)^2 := by
  classical
  let D (x : BoolCube n) := (φ x : ℝ) - 1
  let a := boolFourierCoeff n f
  have coeffBound (U) : |boolFourierCoeff n D U| ≤ ε := by
    rw [show D = (fun x => (φ x : ℝ) - (fun _ : BoolCube n => (1 : ℝ)) x) by rfl,
      boolFourierCoeff_sub, boolFourierCoeff_const]
    by_cases hz : U = ∅
    · subst U; simpa [← expect_eq_boolFourierCoeff_empty, hn] using hε
    · simpa [hz] using hb U hz
  have decomp (x) : D x * f x ^ 2 =
      ∑ S, ∑ T, (a S * a T) * (D x * cubeChi n (S ∆ T) x) := by
    conv_lhs => rw [← sum_boolFourierCoeff_mul_cubeChi f x, sq, sum_mul]
    simp_rw [mul_sum, ← pairChar]
    refine sum_congr rfl fun S _ => sum_congr rfl fun T _ => ?_
    dsimp [a]; ring
  have avg : (𝔼 x, (φ x : ℝ) * f x ^ 2) - (𝔼 x, f x ^ 2) =
      ∑ S, ∑ T, (a S * a T) * boolFourierCoeff n D (S ∆ T) := by
    rw [← expect_sub_distrib]
    calc _ = 𝔼 x, D x * f x ^ 2 := expect_congr rfl fun x _ => by dsimp [D]; ring
      _ = _ := by simp_rw [decomp, expect_sum_comm, ← mul_expect, ← boolFourierCoeff_eq_expect]
  rw [avg]
  calc _ ≤ ∑ S, |∑ T, a S * a T * boolFourierCoeff n D (S ∆ T)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ S, ∑ T, |a S| * |a T| * ε := by
      apply sum_le_sum; intro S _
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun T _ => ?_)
      simp only [abs_mul]; exact mul_le_mul_of_nonneg_left (coeffBound _) (by positivity)
    _ = _ := by
      simp only [sq, sum_mul, mul_sum]
      refine sum_congr rfl fun S _ => sum_congr rfl fun T _ => ?_
      dsimp [a]; ring

end BooleanCube
