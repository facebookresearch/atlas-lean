/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open Real MeasureTheory ProbabilityTheory

/-- **Gaussian noise evaluates a multilinear score at its scaled input.**
Let $F$ be a real multilinear polynomial on $n$ real coordinates, with one coefficient
per square-free monomial. For a fixed input $z$ and $-1\le r\le1$, independently draw a
standard Gaussian in each coordinate of $g$. The Gaussian noise operator, which averages
$F(rz+\sqrt{1-r^2}\,g)$ over $g$, returns $F(rz)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, displayed Gaussian noise operator in Definition 11.12 and Fact 11.13, p.
330. -/
theorem gaussian_noise_multilinear (n : ℕ) (a : Finset (Fin n) → ℝ) (z : Fin n → ℝ)
    (r : Set.Icc (-1 : ℝ) 1) :
    let F := fun (y : Fin n → ℝ) => ∑ S, a S * ∏ i ∈ S, y i
    (∫ g : Fin n → ℝ, F (fun i => r*z i + sqrt (1-(r:ℝ)^2)*g i)
      ∂Measure.pi (fun _ => gaussianReal 0 1)) = F (fun i => r*z i) := by
  classical
  intro F; let μ := gaussianReal 0 1; let c := sqrt (1-(r:ℝ)^2)
  let term (S : Finset (Fin n)) i (t : ℝ) := if i∈S then (r:ℝ)*z i+c*t else 1
  have identity : Integrable (fun t : ℝ => t) μ :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)
  have int S i : Integrable (term S i) μ := by
    by_cases h : i∈S
    · simp only [term,ite_eq_left h]; apply integrable_const_add_iff.mpr
      exact identity.const_mul c
    · simpa only [term,ite_eq_right h] using integrable_const (μ := μ) (1:ℝ)
  have loc S i : (∫ t,term S i t ∂μ) = if i∈S then (r:ℝ)*z i else 1 := by
    by_cases h : i∈S
    · simp only [term,ite_eq_left h,integral_add (integrable_const _) (identity.const_mul _),
        integral_const,probReal_univ,one_smul]
      rw [integral_const_mul c (fun t : ℝ => t)]; simp [μ,integral_id_gaussianReal]
    · simp [term,h]
  have view S (g : Fin n → ℝ) : (∏ i ∈ S,((r:ℝ)*z i+c*g i))=∏ i,term S i (g i) := by simp [term]
  dsimp only [F]; change (∫ g : Fin n → ℝ, ∑ S,a S*∏ i ∈ S,((r:ℝ)*z i+c*g i)
    ∂Measure.pi (fun _ => μ))=_
  simp_rw [view]; rw [integral_finsetSum]; swap
  · intro S _; exact (Integrable.fintype_prod (int S)).const_mul _
  apply sum_congr rfl; intro S _; rw [integral_const_mul,integral_fintype_prod_eq_prod]
  simp_rw [loc]; simp

end MathlibExt.Complexity
