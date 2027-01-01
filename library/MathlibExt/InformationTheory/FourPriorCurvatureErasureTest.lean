/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Four prior readings rule out a quadratic reciprocal-information curve for three outputs.**
In a binary mixture experiment the three output masses at prior $r$ are $u(r-a)$,
$v(r-b)$ and $w(r-c)$. They sum to one for every $r$; the slopes are nonzero and the three
zeros $a,b,c$ are distinct. At four equally spaced priors, with positive spacing and all
three output masses positive, form the reciprocal Fisher information about the mixing
proportion. Its third finite difference is nonzero. Thus a quadratic cannot interpolate
these readings, as would be required for a nonconstant binary readout subject only to a
prior-independent erasure. The priors need not include either endpoint.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.46, p. 184, asks about Fisher information under processing.
Proved here: the four-prior obstruction for three distinct moving output masses.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem four_prior_curvature_erasure_test (u v w a b c t h : ℝ) (hh : 0 < h)
    (mass : u + v + w = 0) (base : u * a + v * b + w * c = -1)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (interior : ∀ i : Fin 4, let r := t+(i.val:ℝ)*h
      0<u*(r-a) ∧ 0<v*(r-b) ∧ 0<w*(r-c)) :
    let J := fun r : ℝ => u^2/(u*(r-a))+v^2/(v*(r-b))+w^2/(w*(r-c))
    1/J (t+3*h)-3/J (t+2*h)+3/J (t+h)-1/J t≠0 := by
  intro J; let K := u*b*c+v*a*c+w*a*b
  let D := fun r : ℝ => (r-a)*(r-b)*(r-c)
  have numer r : u*(r-b)*(r-c)+v*(r-a)*(r-c)+w*(r-a)*(r-b)=K-r := by
    dsimp only [K]; linear_combination (r^2-r*(a+b+c))*mass+r*base
  have at₀ := interior 0; norm_num at at₀
  have un : u≠0 := (mul_ne_zero_iff.mp at₀.1.ne').1
  have vn : v≠0 := (mul_ne_zero_iff.mp at₀.2.1.ne').1
  have wn : w≠0 := (mul_ne_zero_iff.mp at₀.2.2.ne').1
  have ka : K≠a := by
    intro e; have z := numer a; rw [e,sub_self] at z; simp only [zero_mul,mul_zero,add_zero] at z
    exact (mul_ne_zero (mul_ne_zero un (sub_ne_zero.mpr ab)) (sub_ne_zero.mpr ac)) z
  have kb : K≠b := by
    intro e; have z := numer b; rw [e,sub_self] at z
    simp only [zero_mul,mul_zero,add_zero,zero_add] at z
    exact (mul_ne_zero (mul_ne_zero vn (sub_ne_zero.mpr ab.symm)) (sub_ne_zero.mpr bc)) z
  have kc : K≠c := by
    intro e; have z := numer c; rw [e,sub_self] at z
    simp only [mul_zero,add_zero,zero_add] at z
    exact (mul_ne_zero (mul_ne_zero wn (sub_ne_zero.mpr ac.symm)) (sub_ne_zero.mpr bc.symm)) z
  have dk : D K≠0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ka) (sub_ne_zero.mpr kb)) (sub_ne_zero.mpr kc)
  have form r (p : 0<u*(r-a) ∧ 0<v*(r-b) ∧ 0<w*(r-c)) :
      K-r≠0 ∧ 1/J r=D r/(K-r) := by
    have l := (mul_ne_zero_iff.mp p.1.ne').2; have m := (mul_ne_zero_iff.mp p.2.1.ne').2
    have n := (mul_ne_zero_iff.mp p.2.2.ne').2
    have pos : 0<J r := by
      dsimp only [J]; exact add_pos (add_pos (div_pos (sq_pos_of_ne_zero un) p.1)
        (div_pos (sq_pos_of_ne_zero vn) p.2.1)) (div_pos (sq_pos_of_ne_zero wn) p.2.2)
    have eq : J r*D r=K-r := by rw [←numer]; dsimp only [J,D]; field_simp
    have nz : K-r≠0 := eq ▸ mul_ne_zero pos.ne' (mul_ne_zero (mul_ne_zero l m) n)
    refine ⟨nz,?_⟩; apply (div_eq_div_iff pos.ne' nz).mpr; linarith only [eq]
  have f₀ := form _ at₀
  have f₁ := form (t+h) (by convert interior 1 using 1 <;> norm_num)
  have f₂ := form (t+2*h) (by convert interior 2 using 1 <;> norm_num)
  have f₃ := form (t+3*h) (by convert interior 3 using 1 <;> norm_num)
  rw [show 3/J (t+h)=3*(1/J (t+h)) by ring,show 3/J (t+2*h)=3*(1/J (t+2*h)) by ring,
    f₀.2,f₁.2,f₂.2,f₃.2]
  let B := fun r : ℝ => r^2+(K-a-b-c)*r+K^2-K*(a+b+c)+a*b+b*c+a*c
  have div r (rn : K-r≠0) : D r/(K-r)=D K/(K-r)-B r := by
    dsimp only [B,D]; field_simp; ring
  rw [div _ f₀.1,div _ f₁.1,div _ f₂.1,div _ f₃.1]
  have quad : B (t+3*h)-3*B (t+2*h)+3*B (t+h)-B t=0 := by dsimp only [B]; ring
  intro zero; have residual : D K/(K-(t+3*h))-3*(D K/(K-(t+2*h)))+
      3*(D K/(K-(t+h)))-D K/(K-t)=0 := by linarith only [zero,quad]
  let s := K-t
  have nz₀ : s≠0 := f₀.1
  have nz₁ : s-h≠0 := by simpa only [s,sub_add_eq_sub_sub] using f₁.1
  have nz₂ : s-2*h≠0 := by simpa only [s,sub_add_eq_sub_sub] using f₂.1
  have nz₃ : s-3*h≠0 := by simpa only [s,sub_add_eq_sub_sub] using f₃.1
  simp only [sub_add_eq_sub_sub] at residual
  change D K/(s-3*h)-3*(D K/(s-2*h))+3*(D K/(s-h))-D K/s=0 at residual
  apply (mul_ne_zero (show 6*h^3≠0 by positivity) dk)
  have clearDen (z l m n p : ℝ) (lp : l≠0) (mp : m≠0) (np : n≠0) (pp : p≠0) :
      (z/l-3*(z/m)+3*(z/n)-z/p)*(l*m*n*p)=z*(m*n*p-3*l*n*p+3*l*m*p-l*m*n) := by
    field_simp
  have e := clearDen (D K) _ _ _ _ nz₃ nz₂ nz₁ nz₀
  rw [residual,zero_mul] at e; linear_combination -e

end InformationTheory
