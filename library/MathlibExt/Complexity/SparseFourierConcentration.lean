/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **Concentration on a small set of Fourier coefficients.** Let $L$ be the sum of the absolute
Fourier coefficients of a real-valued function on the Boolean cube. For every $\varepsilon>0$
there is a set of at most $L^2/\varepsilon$ frequencies outside which the sum of the squared
coefficients is at most $\varepsilon$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Definition 3.28, p. 79, defines concentration by the squared Fourier tail;
Exercise 3.16, p. 87, asks for a frequency set with size at most the squared spectral one-norm
divided by $\varepsilon$. The existence bound is proved here. -/
theorem exists_sparse_spectrum {n : ℕ} (f : BoolCube n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset (Finset (Fin n)),
      (F.card : ℝ) ≤ (∑ S, |boolFourierCoeff n f S|) ^ 2 / ε ∧
      ∑ S ∈ Fᶜ, boolFourierCoeff n f S ^ 2 ≤ ε := by
  classical
  let a := boolFourierCoeff n f
  let L := ∑ S, |a S|
  have hL : 0 ≤ L := sum_nonneg fun _ _ => abs_nonneg _
  have single (S) : |a S| ≤ L := single_le_sum (fun T _ => abs_nonneg (a T)) (mem_univ S)
  rcases hL.eq_or_lt with he | hp
  · have zero (S) : a S = 0 := abs_nonpos_iff.mp (he ▸ single S)
    refine ⟨∅, by simp only [card_empty, Nat.cast_zero]; positivity, ?_⟩
    change ∑ S ∈ (∅ : Finset (Finset (Fin n)))ᶜ, a S ^ 2 ≤ ε
    simpa [zero] using hε.le
  let F := univ.filter fun S => ε / L ≤ |a S|
  have partBound (A : Finset (Finset (Fin n))) : ∑ S ∈ A, |a S| ≤ L :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
  refine ⟨F, ?_, ?_⟩
  · have bound : ∑ _S ∈ F, ε / L ≤ ∑ S ∈ F, |a S| :=
      sum_le_sum fun S h => (mem_filter.mp h).2
    have b := bound.trans (partBound F)
    simp only [sum_const, nsmul_eq_mul, ← mul_div_assoc] at b
    change (F.card : ℝ) ≤ L ^ 2 / ε
    apply (le_div_iff₀ hε).mpr
    simpa [sq] using (div_le_iff₀ hp).mp b
  · change (∑ S ∈ Fᶜ, a S ^ 2) ≤ ε
    calc
      _ ≤ ∑ S ∈ Fᶜ, ε / L * |a S| := by
        apply sum_le_sum
        intro S hS
        have h : |a S| < ε / L := by simpa [F] using hS
        calc a S ^ 2 = |a S| * |a S| := by rw [← sq, sq_abs]
          _ ≤ _ := mul_le_mul_of_nonneg_right h.le (abs_nonneg _)
      _ = ε / L * ∑ S ∈ Fᶜ, |a S| := (mul_sum ..).symm
      _ ≤ ε / L * L := mul_le_mul_of_nonneg_left (partBound _) (div_nonneg hε.le hp.le)
      _ = ε := div_mul_cancel₀ _ hp.ne'

end BooleanCube
