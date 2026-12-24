/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

namespace InformationTheory
open Real MeasureTheory Set intervalIntegral

private lemma tailMoment (z : ℝ) : (∫ x : ℝ in Ioi 0,exp (-x)*(x+z)^2)=2+2*z+z^2 := by
  let g := fun j (x : ℝ) => x^(j:ℕ)*exp (-x)
  have mom (j : ℕ) : (∫ x : ℝ in Ioi 0,g j x)=j.factorial := by
    have h := integral_rpow_mul_exp_neg_mul_Ioi (a:=(j:ℝ)+1) (r:=1) (by positivity) one_pos
    simpa [g,Gamma_nat_eq_factorial] using h
  have intg j : IntegrableOn (g j) (Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [mom]; positivity)
  have pt x : exp (-x)*(x+z)^2=g 2 x+(2*z)*g 1 x+z^2*g 0 x := by dsimp only [g]; ring
  simp_rw [pt]; rw [integral_add (f:=fun x => g 2 x+(2*z)*g 1 x) (g:=fun x => z^2*g 0 x)
    ((intg 2).add ((intg 1).const_mul _)) ((intg 0).const_mul _),
    integral_add (intg 2) ((intg 1).const_mul _),
    MeasureTheory.integral_const_mul,MeasureTheory.integral_const_mul,mom,mom,mom]
  norm_num [Nat.factorial]

/-- **Optimal three-level dead-zone quantization of a unit Laplace source.**
Put thresholds at $-t,t$, $t\ge0$, and allow arbitrary real reconstruction values on the
left, center and right. The unique optimum has $t=1$ and levels $-2,0,2$, with squared
distortion $2-4/e$. At fixed $t$, the excess over $2-e^{-t}(1+t)^2$ is a sum of squared
reconstruction displacements weighted by the three cell probabilities. At $t=0$ the
central reconstruction has no effect. The risk integrals use the exponential magnitude
and equiprobable signs of the Laplace law.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §§24.1.2–24.1.3, pp. 479–481 (nonuniform scalar quantization).
Proved here: the Laplace dead-zone optimum, uniqueness and fixed-cut distortion.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem laplace_dead_zone_optimum :
    let R := fun t a b c : ℝ => (∫ x in (0:ℝ)..t,exp (-x)*(((x-b)^2+(-x-b)^2)/2)) +
      exp (-t)/2*((∫ x : ℝ in Ioi 0,exp (-x)*(x+(t+a))^2)+
        ∫ x : ℝ in Ioi 0,exp (-x)*(x+(t-c))^2)
    let V := 2-4/exp 1
    (∀ t a b c,R t a b c = 2-exp (-t)*(1+t)^2+(1-exp (-t))*b^2+
      exp (-t)/2*((a+(t+1))^2+(c-(t+1))^2)) ∧
      IsLeast {y | ∃ t ≥ 0, ∃ a b c,R t a b c=y} V ∧
      ∀ t ≥ 0, ∀ a b c, R t a b c=V ↔ t=1 ∧ a= -2 ∧ b=0 ∧ c=2 := by
  intro R V
  have val (t a b c : ℝ) : R t a b c = 2-exp (-t)*(1+t)^2+(1-exp (-t))*b^2+
      exp (-t)/2*((a+(t+1))^2+(c-(t+1))^2) := by
    let F := fun x : ℝ => -(x^2+2*x+2+b^2)*exp (-x)
    have der x : HasDerivAt F (exp (-x)*(((x-b)^2+(-x-b)^2)/2)) x := by
      convert ((((((hasDerivAt_id x).pow 2).add
        ((hasDerivAt_id x).const_mul 2)).add_const 2).add_const (b^2)).neg.mul
        (hasDerivAt_id x).neg.exp) using 1
      · rfl
      · dsimp; ring
    have h := integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=t) (fun x _ => der x)
      ((by fun_prop : Continuous fun x : ℝ =>
        exp (-x)*(((x-b)^2+(-x-b)^2)/2)).intervalIntegrable ..)
    dsimp only [R]; rw [h,tailMoment,tailMoment]; simp [F]; ring
  have cost (t : ℝ) (ht : 0≤t) : exp (-t)*(1+t)^2 ≤ 4/exp 1 ∧
      (exp (-t)*(1+t)^2=4/exp 1 → t=1) := by
    let x := (t-1)/2
    have id : exp (-t)*(2*exp x)^2=4/exp 1 := by
      rw [mul_pow,sq (exp x),←exp_add,show (2:ℝ)^2=4 by norm_num]
      rw [show exp (-t)*(4*exp (x+x))=4*(exp (-t)*exp (x+x)) by ring,←exp_add]
      rw [show -t+(x+x)= -1 by dsimp only [x]; ring,exp_neg]; ring
    have le : 1+t ≤ 2*exp x := by have h := add_one_le_exp x; dsimp [x] at *; linarith
    rw [←id]
    refine ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) le _) (exp_pos _).le,?_⟩
    intro eq; by_contra ne
    have h := add_one_lt_exp (show x≠0 by dsimp only [x]; intro z; apply ne; linarith)
    have lt : 1+t < 2*exp x := by dsimp only [x] at *; linarith
    exact (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ lt (by linarith) (by decide : 2≠0))
      (exp_pos _)).ne eq
  have one : R 1 (-2) 0 2=V := by rw [val]; dsimp [V]; rw [exp_neg]; ring
  have cert t (ht : 0≤t) a b c : V≤R t a b c ∧ (R t a b c=V ↔ t=1 ∧ a= -2 ∧ b=0 ∧ c=2) := by
    have h := cost t ht
    have mid := mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht))) (sq_nonneg b)
    have out := mul_nonneg (show 0≤exp (-t)/2 by positivity)
      (add_nonneg (sq_nonneg (a+(t+1))) (sq_nonneg (c-(t+1))))
    rw [val]; dsimp only [V]; refine ⟨by linarith only [h.1,mid,out],⟨?_,?_⟩⟩
    · intro eq; have et := h.2 (by linarith only [eq,h.1,mid,out]); subst t
      have zm : (1-exp (-1))*b^2=0 := by linarith only [eq,h.1,mid,out]
      have zo : exp (-1)/2*((a+(1+1))^2+(c-(1+1))^2)=0 := by linarith only [eq,h.1,mid,out]
      have both := (mul_eq_zero.mp zo).resolve_left (by positivity)
      have be := sq_eq_zero_iff.mp ((mul_eq_zero.mp zm).resolve_left
        (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))).ne')
      exact ⟨rfl,by nlinarith [sq_nonneg (c-2)],be,by nlinarith [sq_nonneg (a+2)]⟩
    · rintro ⟨rfl,rfl,rfl,rfl⟩; rw [exp_neg]; ring
  exact ⟨val,⟨⟨1,zero_le_one,-2,0,2,one⟩,fun _ ⟨t,ht,a,b,c,e⟩ => e ▸ (cert t ht a b c).1⟩,
    fun t ht a b c => (cert t ht a b c).2⟩

end InformationTheory
