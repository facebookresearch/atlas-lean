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
open Real MeasureTheory Set

/-- **Two angular harmonics recover a uniform arc under uniform background contamination.**
An angle is uniform on an arc of half-width $h$ centered at $c$ with probability $a>0$,
and otherwise uniform on the circle. Assume $0<h<\pi$. The first resultant has magnitude
$a\sin(h)/h$ and fixes the center direction. Projecting the second harmonic onto twice
that direction gives the first magnitude times $\cos h$. This signed projection separates
wide arcs from narrow ones. The four harmonic coordinates identify the half-width, mixing
fraction and center direction; an absolute ratio of the two magnitudes would lose the sign.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334 (uniform coordinates).
Proved here: the circular-mixture harmonic inverse, including the signed width statistic.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem contaminated_arc_harmonic_inverse :
    let E := fun (a c h : ℝ) (f : ℝ → ℝ) => a*(∫ u in -h..h,f (c+u))/(2*h)+
      (1-a)*(∫ u in (0:ℝ)..2*π,f u)/(2*π)
    let obs := fun a c h => (E a c h cos,E a c h sin,
      E a c h (fun u => cos (2*u)),E a c h (fun u => sin (2*u)))
    ∀ a c h : ℝ,0<a → h∈Ioo 0 π → let x := E a c h cos; let y := E a c h sin
      let v := E a c h (fun u => cos (2*u)); let w := E a c h (fun u => sin (2*u))
      let R := sqrt (x^2+y^2)
      R=a*sin h/h ∧ x/R=cos c ∧ y/R=sin c ∧
      (v*((x/R)^2-(y/R)^2)+w*(2*(x/R)*(y/R)))/R=cos h ∧
      ∀ b d k : ℝ,0<b → k∈Ioo 0 π →
        (obs a c h=obs b d k ↔ a=b ∧ h=k ∧ cos c=cos d ∧ sin c=sin d) := by
  intro E obs
  have means a c h (p : 0<h) : obs a c h=(a*sin h/h*cos c,a*sin h/h*sin c,
      a*sin h/h*cos h*cos (2*c),a*sin h/h*cos h*sin (2*c)) := by
    have c1 : (∫ u in -h..h,cos (c+u))=2*sin h*cos c := by
      rw [intervalIntegral.integral_comp_add_left cos c,integral_cos]; simp [sin_add]; ring
    have s1 : (∫ u in -h..h,sin (c+u))=2*sin h*sin c := by
      rw [intervalIntegral.integral_comp_add_left sin c,integral_sin]; simp [cos_add]; ring
    have c2 (l u : ℝ) : (∫ x in l..u,cos (2*x))=(sin (2*u)-sin (2*l))/2 := by
      rw [intervalIntegral.integral_comp_mul_left cos (by norm_num : (2:ℝ)≠0),integral_cos]
      simp; ring
    have s2 (l u : ℝ) : (∫ x in l..u,sin (2*x))=(cos (2*l)-cos (2*u))/2 := by
      rw [intervalIntegral.integral_comp_mul_left sin (by norm_num : (2:ℝ)≠0),integral_sin]
      simp; ring
    dsimp only [obs,E]; rw [c1,s1,intervalIntegral.integral_comp_add_left (fun x => cos (2*x)) c,
      intervalIntegral.integral_comp_add_left (fun x => sin (2*x)) c,
      c2,c2,s2,s2,integral_cos,integral_sin]
    simp only [mul_zero,sin_zero,cos_zero,sin_two_pi,cos_two_pi,sub_self,mul_zero,zero_div,add_zero]
    rw [show 2*(2*π)=2*π+2*π by ring,sin_add,cos_add]; simp only [sin_two_pi,cos_two_pi]
    rw [mul_add,mul_add]; simp [sin_add,cos_add,sin_two_mul h,cos_two_mul h]; ring_nf; trivial
  have inv (a c h : ℝ) (ap : 0<a) (hh : h∈Ioo 0 π) : let (x,y,v,w) := obs a c h
      let R := sqrt (x^2+y^2); R=a*sin h/h ∧ x/R=cos c ∧ y/R=sin c ∧
      (v*((x/R)^2-(y/R)^2)+w*(2*(x/R)*(y/R)))/R=cos h := by
    rw [means a c h hh.1]; let r := a*sin h/h
    have rp : 0<r := div_pos (mul_pos ap (sin_pos_of_pos_of_lt_pi hh.1 hh.2)) hh.1
    have rad : sqrt ((r*cos c)^2+(r*sin c)^2)=r := by rw [show (r*cos c)^2+(r*sin c)^2=r^2 by
      linear_combination r^2*(cos_sq_add_sin_sq c),sqrt_sq rp.le]
    change sqrt ((r*cos c)^2+(r*sin c)^2)=r ∧ _; rw [rad]
    have mx : r*cos c/r=cos c := by field_simp
    have my : r*sin c/r=sin c := by field_simp
    refine ⟨rfl,mx,my,?_⟩; change (r*cos h*cos (2*c)*((r*cos c/r)^2-(r*sin c/r)^2)+
      r*cos h*sin (2*c)*(2*(r*cos c/r)*(r*sin c/r)))/r=cos h
    rw [mx,my,show 2*cos c*sin c=sin (2*c) by rw [sin_two_mul]; ring,
      show cos c^2-sin c^2=cos (2*c) by rw [cos_two_mul]; nlinarith only [cos_sq_add_sin_sq c]]
    apply (div_eq_iff rp.ne').mpr
    linear_combination r*cos h*(cos_sq_add_sin_sq (2*c))
  intro a c h ap hh x y v w R; obtain ⟨r,xc,ys,proj⟩ := inv a c h ap hh
  refine ⟨r,xc,ys,proj,?_⟩; intro b d k bp hk; constructor
  · intro eq; have z := inv b d k bp hk; rw [←eq] at z
    obtain ⟨rb,dc,ds,pk⟩ := z
    have he := strictAntiOn_cos.injOn (Ioo_subset_Icc_self hh) (Ioo_subset_Icc_self hk)
      (proj.symm.trans pk)
    have ab : a=b := by
      rw [←he] at rb; have e := r.symm.trans rb
      have non := sin_pos_of_pos_of_lt_pi hh.1 hh.2
      exact mul_right_cancel₀ non.ne' ((div_left_inj₀ hh.1.ne').mp e)
    exact ⟨ab,he,xc.symm.trans dc,ys.symm.trans ds⟩
  · rintro ⟨rfl,rfl,cc,ss⟩; rw [means _ _ _ hh.1,means _ _ _ hh.1]
    simp [cos_two_mul,sin_two_mul,cc,ss]

end InformationTheory
