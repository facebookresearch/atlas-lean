/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import MathlibExt.Analysis.Calculus.Wirtinger

namespace InformationTheory

open Real MeasureTheory Set
open scoped Topology Interval

/-- **Sharp amplitude (Wirtinger) bound behind the minimal-Fisher-information prior.**
Call a pair of functions $h,g:\mathbb R\to\mathbb R$ admissible when $h$ has derivative $g(x)$
at every $x$, $g$ is continuous, $h(-1)=h(1)=0$ and $\int_{-1}^1 h(x)^2\,dx=1$. Then $\pi^2$ is
the least value of $4\int_{-1}^1 g(x)^2\,dx$ over admissible pairs: every admissible pair
gives $4\int_{-1}^1 g(x)^2\,dx\ge\pi^2$, and $h(x)=\cos(\pi x/2)$,
$g(x)=-(\pi/2)\sin(\pi x/2)$ is admissible with $4\int_{-1}^1 g(x)^2\,dx=\pi^2$.
Read as Fisher information of the prior density $h^2$ through the identity
$J(h^2)=4\int_{-1}^1 h'(x)^2\,dx$, this is the source's squared-cosine minimum restricted to
such amplitudes; that identity is not formalized here.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §29.2, (29.8), p. 578 (not read; unverified), and (29.13), p. 580,
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>. The lower bound is
Wirtinger's inequality on $[-1,1]$ with zero endpoint values. -/
public theorem cosine_prior_fisher :
    let ok := fun h g : ℝ → ℝ => (∀ x, HasDerivAt h (g x) x) ∧ Continuous g ∧
      h (-1) = 0 ∧ h 1 = 0 ∧ (∫ x in (-1 : ℝ)..1, h x ^ 2) = 1
    let J := fun g : ℝ → ℝ => 4 * ∫ x in (-1 : ℝ)..1, g x ^ 2
    let h₀ := fun x : ℝ => cos (π / 2 * x)
    let g₀ := fun x : ℝ => -(π / 2) * sin (π / 2 * x)
    IsLeast {r | ∃ h g, ok h g ∧ r = J g} (π ^ 2) ∧ ok h₀ g₀ ∧ J g₀ = π ^ 2 := by
  intro ok J h₀ g₀
  have lower h g (H : ok h g) : π^2 ≤ J g := by
    obtain ⟨der, cg, hl, hr, hn⟩ := H
    have w := MetaMathlibExt.wirtinger_inequality_Icc (by norm_num : (-1 : ℝ) < 1) h g
      (fun x _ => (der x).hasDerivWithinAt) cg.continuousOn hl hr
    rw [hn] at w
    have hpi : (0 : ℝ) < π ^ 2 := by positivity
    have e : ((1 - -1) / π) ^ 2 = 4 / π ^ 2 := by field_simp; norm_num
    rw [e] at w
    dsimp only [J]
    have := (div_mul_eq_mul_div 4 (π ^ 2) (∫ x in (-1 : ℝ)..1, g x ^ 2)) ▸ w
    rw [le_div_iff₀ hpi] at this
    linarith
  have cosI : (∫ x in (-1:ℝ)..1, cos (π/2*x)^2)=1 := by
    have e := intervalIntegral.integral_comp_mul_left (fun x => cos x^2) (a := (-1:ℝ)) (b := 1)
      (show π/2≠0 by positivity)
    simpa [integral_cos_sq,cos_pi_div_two,cos_neg,sin_neg] using e
  have sinI : (∫ x in (-1:ℝ)..1, sin (π/2*x)^2)=1 := by
    have e := intervalIntegral.integral_comp_mul_left (fun x => sin x^2) (a := (-1:ℝ)) (b := 1)
      (show π/2≠0 by positivity)
    simpa [integral_sin_sq,cos_pi_div_two,cos_neg,sin_neg] using e
  have opt : ok h₀ g₀ := by
    refine ⟨fun x => ?_,by dsimp [g₀]; fun_prop,by simp [h₀],by simp [h₀],cosI⟩
    have hh := (hasDerivAt_cos (π/2*x)).comp x ((hasDerivAt_id x).const_mul (π/2))
    change HasDerivAt h₀ _ x at hh; convert hh using 1; dsimp [g₀]; ring
  have attain : J g₀=π^2 := by
    dsimp only [J,g₀]; simp_rw [mul_pow]; rw [intervalIntegral.integral_const_mul,sinI]; ring
  exact ⟨⟨⟨_,_,opt,attain.symm⟩,fun _ ⟨h,g,ok',e⟩ => e ▸ lower h g ok'⟩,opt,attain⟩

end InformationTheory
