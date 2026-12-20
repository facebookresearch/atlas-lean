/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open scoped Topology

@[expose] public section

namespace MathlibExt.Complexity
open Finset

/-- **A discriminant characterizes the scalar bound for quartic sign symmetrization.**
For $c\ge0$, the scalar bound comparing the fair-sign average at $cx$ with $(1+x)^4$
after removing its linear term holds precisely when $c\le1$ and
$6(1-c^2)(1-c^4)\ge4$. In particular $c=1/2$ works. For any such multiplier and centered
finite-law variable $X$, adding an independent fair sign to $cX$ cannot increase the
fourth moment relative to $X$, at any common translation $a$. The exact criterion refers
to the scalar bound and need not be sharp for centered laws.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.15(a–b), p. 316, which asks for a fourth-power scalar
inequality at one half (and asks about a larger numerical value) and its centered random-
variable consequence. The exact polynomial condition on nonnegative multipliers and the finite-
law contraction are proved here; no sharpness for the centered-law problem or general product
theorem is claimed. -/
theorem quartic_sign_symmetrization (c : ℝ) (hc : 0 ≤ c) :
    let valid := c ≤ 1 ∧ 4 ≤ 6*(1-c^2)*(1-c^4)
    ((∀ x : ℝ, 1+6*c^2*x^2+c^4*x^4 ≤ 1+6*x^2+4*x^3+x^4) ↔ valid) ∧
      (c = 1/2 → valid) ∧ (valid → ∀ {I : Type} [Fintype I] (w X : I → ℝ),
        (∀ i, 0 ≤ w i) → (∑ i,w i*X i)=0 → ∀ a : ℝ,
        (∑ i,w i*((a+c*X i)^4+(a-c*X i)^4)/2) ≤ ∑ i,w i*(a+X i)^4) := by
  intro valid; let A := 1-c^4; let B := 6*(1-c^2)
  have criterion : (∀ x : ℝ, 0 ≤ A*x^2+4*x+B) ↔ valid := by
    constructor
    · intro H; have b := H 0; simp only [pow_succ,mul_zero,zero_add] at b
      have disc := discrim_le_zero (a := A) (b := (4:ℝ)) (c := B) (by simpa [sq] using H)
      dsimp only [discrim,A,B] at disc; dsimp only [B] at b; exact ⟨by nlinarith,by nlinarith⟩
    · rintro ⟨le,det⟩ x; have a : 0<A := by
        have h := pow_le_one₀ hc le (n := 4); dsimp only [A]; by_contra! ne
        have z : 1-c^4=0 := by linarith
        rw [z,mul_zero] at det; linarith
      have d : 0≤4*A*B-16 := by dsimp [A,B]; nlinarith only [det]
      apply nonneg_of_mul_nonneg_left _ (show 0 < 4*A by positivity)
      nlinarith only [sq_nonneg (2*A*x+4),d]
  have half : c=1/2 → valid := by rintro rfl; norm_num [valid]
  refine ⟨⟨?_,?_⟩,half,?_⟩
  · intro H; apply criterion.mp; intro x
    have pp (t : ℝ) (ht : t ≠ 0) : 0 ≤ A*t^2+4*t+B := by
      apply (nonneg_of_mul_nonneg_left _ (sq_pos_of_ne_zero ht)); dsimp [A,B]; nlinarith only [H t]
    by_cases h : x=0
    · subst x; have cont : Continuous (fun t : ℝ => A*t^2+4*t+B) := by fun_prop
      have t : Filter.Tendsto (fun x => A*x^2+4*x+B) (𝓝[>] 0) (𝓝 (A*0^2+4*0+B)) :=
        cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      apply ge_of_tendsto t
      filter_upwards [self_mem_nhdsWithin] with t ht using pp t ht.ne'
    · exact pp _ h
  · intro v x; have h := mul_nonneg (sq_nonneg x) (criterion.mpr v x)
    dsimp [A,B] at h; linarith [h]
  · intro v I _ w X nn mean a
    have quad y : 0≤B*a^2+4*a*y+A*y^2 := by
      by_cases zero : a=0
      · rw [zero]; simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,zero_add]
        exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hc v.1)) (sq_nonneg _)
      · have h := mul_nonneg (sq_nonneg a) (criterion.mpr v (y/a))
        field_simp [zero] at h; nlinarith only [h]
    have pt i : w i*((a+c*X i)^4+(a-c*X i)^4)/2 ≤ w i*(a+X i)^4-4*a^3*(w i*X i) := by
      have h := mul_nonneg (nn i) (mul_nonneg (sq_nonneg (X i)) (quad (X i)))
      dsimp [A,B] at h; nlinarith only [h]
    have h := sum_le_sum (s := univ) (fun i _ => pt i)
    simpa [sum_sub_distrib,← mul_sum,mean] using h

end MathlibExt.Complexity
