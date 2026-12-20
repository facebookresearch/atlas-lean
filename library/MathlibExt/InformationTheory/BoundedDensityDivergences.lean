/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real

private lemma density_point {x y c C : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y)
    (hX : x ≤ C) (hY : y ≤ C) :
    (x-y)^2 / (4*C) ≤ (√x-√y)^2 ∧ (√x-√y)^2 ≤ x*log (x/y)-x+y ∧
    x*log (x/y)-x+y ≤ (x-y)^2/y ∧ (x-y)^2/y ≤ (x-y)^2/c := by
  have x0 := hc.trans_le hx; have y0 := hc.trans_le hy
  have a := sqrt_pos.mpr x0; have b := sqrt_pos.mpr y0
  have a2 := sq_sqrt x0.le; have b2 := sq_sqrt y0.le
  refine ⟨?_, ?_, ?_, div_le_div_of_nonneg_left (sq_nonneg _) hc hy⟩
  · rw [div_le_iff₀ (by linarith : 0 < 4*C)]
    have h : (√x+√y)^2 ≤ 4*C := by nlinarith [sq_nonneg (√x-√y)]
    calc (x-y)^2 = (√x-√y)^2 * (√x+√y)^2 := by rw [← a2, ← b2]; ring_nf; simp [a.le,b.le]
         _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)
  · have h := log_le_sub_one_of_pos (div_pos b a)
    rw [log_div b.ne' a.ne', log_sqrt x0.le, log_sqrt y0.le] at h
    rw [log_div x0.ne' y0.ne']; have hh := (mul_le_mul_of_nonneg_left h x0.le)
    have e : x*(√y/√x) = √x*√y := by field_simp; nlinarith [a2]
    nlinarith [e]
  · have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos x0 y0)) x0.le
    apply (le_div_iff₀ y0).mpr
    have hh := mul_le_mul_of_nonneg_right h y0.le
    rw [show x * (x/y-1) * y = x*(x-y) by field_simp] at hh
    nlinarith

/-- **Equivalence of losses for bounded densities.** For two densities between $c>0$ and $C$
relative to a common finite-alphabet weight, squared Hellinger loss, KL in nats and Pearson
chi-square loss lie in increasing order. Their range is bounded on the left and right by
squared $L^2$ error divided by $4C$ and $c$, respectively. Hellinger loss here has no factor
of one half.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Lemma 32.19, p. 623. Here $f$ and $g$ are densities for the same finite
reference measure. The squared error uses that measure, the KL term is $D(f\Vert g)$, and
the Pearson denominator is $g$. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem bounded_density_divergences {A : Type*} [Fintype A] (w f g : A → ℝ) {c C : ℝ}
    (hw : ∀ x, 0 ≤ w x) (hc : 0 < c) (hf : ∀ x, c ≤ f x ∧ f x ≤ C)
    (hg : ∀ x, c ≤ g x ∧ g x ≤ C) (hnf : ∑ x, w x * f x = 1) (hng : ∑ x, w x * g x = 1) :
    let L := ∑ x, w x*(f x-g x)^2
    let H := ∑ x, w x*(√(f x)-√(g x))^2
    let D := ∑ x, w x*f x*log (f x/g x)
    let χ := ∑ x, w x*((f x-g x)^2/g x)
    L / (4*C) ≤ H ∧ H ≤ D ∧ D ≤ χ ∧ χ ≤ L/c := by
  let mid := fun x => f x*log (f x/g x)-f x+g x
  have hmid : ∑ x, w x*mid x = ∑ x, w x*f x*log (f x/g x) := by
    dsimp only [mid]; simp only [mul_add, mul_sub, ← mul_assoc, sum_add_distrib,
      sum_sub_distrib, hnf, hng, sub_add_cancel]
  have h (x) := density_point hc (hf x).1 (hg x).1 (hf x).2 (hg x).2
  dsimp only
  refine ⟨?_, hmid ▸ ?_, hmid ▸ ?_, ?_⟩
  · rw [sum_div]; apply sum_le_sum; intro x _; rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h x).1 (hw x)
  · exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x).2.1 (hw x)
  · exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x).2.2.1 (hw x)
  · rw [sum_div]; exact sum_le_sum fun x _ => by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (h x).2.2.2 (hw x)

end InformationTheory
