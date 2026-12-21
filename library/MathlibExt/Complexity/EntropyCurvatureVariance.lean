/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Filter Finset Real
open scoped Topology BigOperators

private lemma jet (A B : ℝ) :
    let q := fun t : ℝ => 1+A*t+B*t^2
    Tendsto (fun t => (q t*log (q t)-A*t)/t^2) (𝓝[≠] 0) (𝓝 (B+A^2/2)) := by
  intro q
  let d t := A+2*B*t; let v t := d t*(log (q t)+1)-A
  have dq t : HasDerivAt q (d t) t := by
    have h := (((hasDerivAt_id t).const_mul A).const_add 1).add
      (((hasDerivAt_id t).pow 2).const_mul B)
    convert h using 1
    · rfl
    · simp [d]; ring
  have q0 : q 0=1 := by simp [q]
  have near : ∀ᶠ t in 𝓝[≠] (0:ℝ), q t≠0 :=
    ((dq 0).continuousAt.eventually_ne (by simp [q])).filter_mono nhdsWithin_le_nhds
  have deriveQ (t : ℝ) (ne : q t≠0) : HasDerivAt (fun t => q t*log (q t)-A*t) (v t) t := by
    convert ((dq t).mul ((dq t).log ne)).sub ((hasDerivAt_id t).const_mul A) using 1
    all_goals first | rfl | (change d t*(log (q t)+1)-A=_; field_simp [ne])
  have dd : HasDerivAt d (2*B) 0 := by
    simpa [d] using (((hasDerivAt_id (0:ℝ)).const_mul (2*B)).const_add A)
  have dv : HasDerivAt v (2*B+A^2) 0 := by
    convert (dd.mul (((dq 0).log (by simp [q])).add_const 1)).sub_const A using 1
    simp [d,q]; ring
  have v0 : v 0=0 := by simp [v,d,q]
  apply HasDerivAt.lhopital_zero_nhdsNE (near.mono fun t ht => deriveQ t ht)
    (Eventually.of_forall fun t => (by simpa using (hasDerivAt_pow 2 t) :
      HasDerivAt (fun x : ℝ => x^2) (2*t) t))
  · filter_upwards [self_mem_nhdsWithin] with t ht; exact mul_ne_zero two_ne_zero ht
  · simpa [q] using ((deriveQ 0 (by simp [q])).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  · have cont : Continuous (fun t : ℝ => t^2) := by fun_prop
    simpa only [zero_pow (by decide : 2≠0)] using
      (cont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  · have h := dv.tendsto_slope_zero.div_const 2
    convert h using 1
    · ext t; simp [v0,div_eq_mul_inv]; ring
    · congr 1; ring

/-- **The second-order response of cube entropy is twice the variance.**
Write $\operatorname{Ent}(h)=\mathbb E[h\ln h]-\mathbb E[h]\ln\mathbb E[h]$ on the fair bit cube.
For any real $f$, the entropy of $(1+t f)^2$ divided by $t^2$ tends to twice the variance
as nonzero real $t$ tends to zero. In particular an entropy bound by twice total influence
for squared tests implies the cube Poincaré inequality, even for constant tests.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.24(a–b), p. 320, which asks for the small-perturbation
expansion and the deduction of Poincaré from log-Sobolev. The limit formulation includes zero-
variance tests and uses natural logarithms. -/
theorem entropy_curvature_variance {n : ℕ} (f : BoolCube n → ℝ) :
    let E := fun h : BoolCube n → ℝ => 𝔼 x, h x
    let ent := fun h : BoolCube n → ℝ => E (fun x => h x * log (h x)) - E h * log (E h)
    Tendsto (fun t : ℝ => ent (fun x => (1+t*f x)^2) / t^2) (𝓝[≠] 0) (𝓝 (2*boolVariance f)) ∧
      ((∀ g : BoolCube n → ℝ, ent (fun x => g x ^ 2) ≤ 2 * boolTotalInfluence g) →
        boolVariance f ≤ boolTotalInfluence f) := by
  intro E ent
  let A := 2*E f; let B := E fun x => f x^2
  have mean t : E (fun x => (1+t*f x)^2)=1+A*t+B*t^2 := by
    have pt x : (1+t*f x)^2=1+t*(2*f x)+t^2*f x^2 := by ring
    dsimp only [A,B,E]; simp_rw [pt,expect_add_distrib, ← mul_expect,Fintype.expect_const]; ring
  have lim x := jet (2*f x) (f x^2)
  let J (t y : ℝ) := (((1+t*y)^2)*log ((1+t*y)^2)-(2*y)*t)/t^2
  have lj x : Tendsto (fun t => J t (f x)) (𝓝[≠] 0) (𝓝 (3*f x^2)) := by
    convert lim x using 1
    · ext t; simp only [J,show (1+t*f x)^2=1+(2*f x)*t+f x^2*t^2 by ring]
    · congr 1; ring
  have av : Tendsto (fun t => E (fun x => J t (f x))) (𝓝[≠] 0) (𝓝 (E (fun x => 3*f x^2))) := by
    simp only [E,expect_eq_sum_div_two_pow]; exact (tendsto_finsetSum _ fun x _ => lj x).div_const _
  have main : Tendsto (fun t : ℝ => ent (fun x => (1+t*f x)^2)/t^2) (𝓝[≠] 0)
      (𝓝 (2*boolVariance f)) := by
    convert av.sub (jet A B) using 1
    · ext t; dsimp only [ent,J]; rw [mean]
      dsimp only [E,A]; rw [← expect_div,expect_sub_distrib, ← expect_mul, ← mul_expect]
      ring
    · congr 1; dsimp only [E,A,B]; rw [boolVariance_eq_expect_sq_sub_sq, ← mul_expect]; ring
  refine ⟨main,?_⟩; intro lsi
  have scale t : boolTotalInfluence (fun x => 1+t*f x)=t^2*boolTotalInfluence f := by
    dsimp only [boolTotalInfluence,boolInfluence]; rw [mul_sum]; apply sum_congr rfl; intro i _
    rw [mul_expect]; apply expect_congr rfl; intro x _; ring
  have le : 2*boolVariance f≤2*boolTotalInfluence f := by
    apply le_of_tendsto main; filter_upwards [self_mem_nhdsWithin] with t ht
    have h := lsi (fun x => 1+t*f x); rw [scale] at h
    apply (div_le_iff₀ (sq_pos_of_ne_zero (show t≠0 from ht))).mpr; linarith only [h]
  linarith

end BooleanCube
