/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Basic.NNReal.Basic

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open scoped NNReal

/-- **Small bias fools functions of bounded spectral norm.** Let $\phi$ be a nonnegative density
of uniform mean one on the Boolean cube, with every nonconstant parity expectation bounded in
absolute value by $\varepsilon\ge0$. For any real-valued test function $f$, the difference between
its means under $\phi$ and under the uniform distribution has magnitude at most $\varepsilon$
times the sum of the absolute Fourier coefficients of $f$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §6.1, Definition 6.5, p. 144, and §6.4, Lemma 6.38, p. 157. -/
theorem smallBias_mean_error_le {n : ℕ} (φ : BoolCube n → ℝ≥0) (f : BoolCube n → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hn : (𝔼 x, (φ x : ℝ)) = 1)
    (hb : ∀ S : Finset (Fin n), S ≠ ∅ → |boolFourierCoeff n (fun x => (φ x : ℝ)) S| ≤ ε) :
    |(𝔼 x, (φ x : ℝ) * f x) - 𝔼 x, f x| ≤ ε * ∑ S, |boolFourierCoeff n f S| := by
  classical
  let p := boolFourierCoeff n (fun x => (φ x : ℝ))
  let a := boolFourierCoeff n f
  let N := (univ : Finset (Finset (Fin n))).erase ∅
  have he : p ∅ = 1 := (expect_eq_boolFourierCoeff_empty _).symm.trans hn
  have split := sum_erase_add (s := univ) (fun S => p S * a S) (mem_univ ∅)
  rw [he, one_mul] at split
  have eq : (𝔼 x, (φ x : ℝ) * f x) - (𝔼 x, f x) = ∑ S ∈ N, p S * a S := by
    rw [expect_mul_eq_sum_boolFourierCoeff_mul, expect_eq_boolFourierCoeff_empty]
    exact sub_eq_of_eq_add split.symm
  rw [eq]
  calc _ ≤ ∑ S ∈ N, |p S * a S| := abs_sum_le_sum_abs ..
    _ ≤ ∑ S ∈ N, ε * |a S| := sum_le_sum fun S hS => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hb S (ne_of_mem_erase hS)) (abs_nonneg _)
    _ ≤ ∑ S, ε * |a S| := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => mul_nonneg hε (abs_nonneg _))
    _ = _ := (mul_sum ..).symm

end BooleanCube
