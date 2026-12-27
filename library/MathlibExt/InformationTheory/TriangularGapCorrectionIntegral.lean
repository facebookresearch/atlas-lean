/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open MeasureTheory intervalIntegral

/-- **A triangular double integral for a gap-dependent correction, and the best constant.**
For $f:\mathbb R\to\mathbb R$ let $R(f)=2\int_0^1\int_0^{1-g}(x-f(g))^2\,dx\,dg$, an integral over
the triangle $0\le x\le1-g$, $0\le g\le1$. For continuous $f$,
$R(f)=1/24+2\int_0^1(1-g)(f(g)-(1-g)/2)^2\,dg$, so $1/24$ is the least value of $R$ over continuous
$f$, attained at $f(g)=(1-g)/2$. For a constant $c$, $R(c)=1/18+(c-1/3)^2$, and every constant
exceeds the value at $f(g)=(1-g)/2$ by at least $1/72$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of
August 16, 2024, §28.1, pp. 558–560 (estimation under a loss function). Proved here: the integral
identity, its least value and the comparison with constant corrections.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem triangular_gap_correction_integral :
    let R := fun f : ℝ → ℝ => 2*(∫ g in (0:ℝ)..1, ∫ x in (0:ℝ)..(1-g),(x-f g)^2)
    (∀ f : ℝ → ℝ, Continuous f → R f = 1/24+2*(∫ g in (0:ℝ)..1,(1-g)*(f g-(1-g)/2)^2)) ∧
      IsLeast {v | ∃ f : ℝ → ℝ, Continuous f ∧ R f=v} (1/24) ∧
      (∀ c : ℝ, R (fun _ => c)=1/18+(c-1/3)^2) ∧
      (∀ c : ℝ, R (fun _ => c)-R (fun g => (1-g)/2) ≥ 1/72) := by
  intro R
  have arc (g c : ℝ) : (∫ x in (0:ℝ)..(1-g),(x-c)^2) =
      (1-g)^3/3-c*(1-g)^2+c^2*(1-g) := by
    have eq (x : ℝ) : (x-c)^2 = x^2-(2*c)*x+c^2 := by ring
    simp_rw [eq]; rw [intervalIntegral.integral_add (f:=fun x : ℝ => x^2-(2*c)*x)
      (g:=fun _ => c^2)
      ((by fun_prop : Continuous _).intervalIntegrable ..) intervalIntegrable_const,
      intervalIntegral.integral_sub (f:=fun x : ℝ => x^2) (g:=fun x => (2*c)*x)
      ((by fun_prop : Continuous _).intervalIntegrable ..)
      ((by fun_prop : Continuous _).intervalIntegrable ..),
      intervalIntegral.integral_const_mul,integral_pow,integral_id,intervalIntegral.integral_const]
    simp [smul_eq_mul]; ring
  have moment (j : ℕ) : (∫ g in (0:ℝ)..1,(1-g)^j)=1/(j+1:ℕ) := by
    rw [intervalIntegral.integral_comp_sub_left (f:=fun g : ℝ => g^j)]; norm_num [integral_pow]
  have val (f : ℝ → ℝ) (hf : Continuous f) :
      R f=1/24+2*(∫ g in (0:ℝ)..1,(1-g)*(f g-(1-g)/2)^2) := by
    have pt g : (∫ x in (0:ℝ)..(1-g),(x-f g)^2) =
        (1/12)*(1-g)^3+(1-g)*(f g-(1-g)/2)^2 := by rw [arc]; ring
    dsimp only [R]; simp_rw [pt]; rw [intervalIntegral.integral_add
      (f:=fun g : ℝ => (1/12)*(1-g)^3) (g:=fun g : ℝ => (1-g)*(f g-(1-g)/2)^2)
      ((by fun_prop : Continuous _).intervalIntegrable ..)
      ((by fun_prop : Continuous _).intervalIntegrable ..),
      intervalIntegral.integral_const_mul,moment]; norm_num; ring
  have opt : R (fun g => (1-g)/2)=1/24 := by rw [val _ (by fun_prop)]; simp
  have const (c : ℝ) : R (fun _ => c)=1/18+(c-1/3)^2 := by
    dsimp only [R]; simp_rw [arc]; rw [intervalIntegral.integral_add
      (f:=fun g : ℝ => (1-g)^3/3-c*(1-g)^2) (g:=fun g : ℝ => c^2*(1-g))
      ((by fun_prop : Continuous _).intervalIntegrable ..)
      ((by fun_prop : Continuous _).intervalIntegrable ..),
      intervalIntegral.integral_sub (f:=fun g : ℝ => (1-g)^3/3) (g:=fun g => c*(1-g)^2)
      ((by fun_prop : Continuous _).intervalIntegrable ..)
      ((by fun_prop : Continuous _).intervalIntegrable ..),
      intervalIntegral.integral_div,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      moment,moment,show (∫ g in (0:ℝ)..1,1-g)=1/2 by simpa using moment 1]; norm_num; ring
  refine ⟨val,⟨⟨_,by fun_prop,opt⟩,?_⟩,const,?_⟩
  · rintro _ ⟨f,hf,rfl⟩; rw [val f hf]; apply le_add_of_nonneg_right; apply mul_nonneg (by norm_num)
    exact intervalIntegral.integral_nonneg zero_le_one fun g hg =>
      mul_nonneg (sub_nonneg.mpr hg.2) (sq_nonneg _)
  · intro c; rw [const,opt]; nlinarith only [sq_nonneg (c-1/3)]

end InformationTheory
