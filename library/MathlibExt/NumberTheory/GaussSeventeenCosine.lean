/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Gauss's radical for the cosine of the seventeenth part of a turn

## References

* J. S. Milne, *Fields and Galois Theory*, Chapter 1, p. 24.
-/

namespace Real

private def periodPoly (z : ℝ) : ℝ := z^8+z^7-7*z^6-6*z^5+15*z^4+10*z^3-10*z^2-4*z+1

private lemma cosine_root (t : ℝ) (ht : 17 * t = 2 * π) (lt : cos t < 1) :
    periodPoly (2*cos t)=0 := by
  let c := fun n : ℕ => 2*cos (n*t)
  let x := 2*cos t
  have recu (n : ℕ) : c (n+2)=x*c (n+1)-c n := by
    have eq₁ : ((n+2:ℕ):ℝ)*t=((n+1:ℕ):ℝ)*t+t := by push_cast; ring
    have eq₂ : (n:ℝ)*t=((n+1:ℕ):ℝ)*t-t := by push_cast; ring
    dsimp [c,x]; rw [eq₁]; conv_rhs => rhs; rw [eq₂]
    rw [cos_add,cos_sub]; ring
  have start : c 0=2 := by simp [c]
  have next : c 1=x := by simp [c,x]
  have last : c 9=c 8 := by
    change 2*cos (9*t)=2*cos (8*t); rw [show 9*t=2*π-8*t by linarith,cos_two_pi_sub]
  have H : (x-2)*periodPoly x = 0 := by
    dsimp [periodPoly]; replace last := sub_eq_zero.mpr last
    simp only [recu 7,recu 6,recu 5,recu 4,recu 3,recu 2,recu 1,recu 0,start,next] at last
    linear_combination last
  exact (mul_eq_zero.mp H).resolve_left (by dsimp [x]; linarith)

private lemma unique_large {x y : ℝ} (hx : 9 / 5 ≤ x) (hy : 9 / 5 ≤ y)
    (X : periodPoly x = 0) (Y : periodPoly y = 0) : x=y := by
  let p := fun t : ℝ => 390625*t^8+6015625*t^7+37625000*t^6+122278125*t^5+
    218653125*t^4+208083625*t^3+90852950*t^2+10326185*t-1114859
  have eq (z : ℝ) : p (z-9/5)=390625*periodPoly z := by dsimp [p,periodPoly]; ring
  have mono : StrictMonoOn p (Set.Ici 0) := by
    intro a ha b hb h; change 0≤a at ha; change 0≤b at hb
    dsimp [p]; gcongr
  exact sub_left_inj.mp (mono.injOn (sub_nonneg.mpr hx) (sub_nonneg.mpr hy) (by rw [eq,eq,X,Y]))

/-- **Gauss's positive radical expression for the cosine of a seventeenth of a turn.**
With all square roots nonnegative, $16\cos\frac{2\pi}{17}=-1+\sqrt{17}+\sqrt{34-2\sqrt{17}}
+2\sqrt{17+3\sqrt{17}-\sqrt{34-2\sqrt{17}}-2\sqrt{34+2\sqrt{17}}}$.

Source: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf),
v5.10, Chapter 1, p. 24, main displayed Gauss formula. The polynomial and real-root
isolation certificates in this proof are derived here. -/
public theorem gauss_seventeen_gon_cosine_radical :
    let d := √17
    let a := √(34-2*d)
    let b := √(34+2*d)
    16*cos (2*π/17)= -1+d+a+2*√(17+3*d-a-2*b) := by
  intro d a b; let c := √(17+3*d-a-2*b); let y := (-1+d+a+2*c)/8
  have d0 : 0≤d := sqrt_nonneg _; have ds : d^2=17 := sq_sqrt (by norm_num)
  have dl : 41/10<d := by nlinarith
  have du : d<42/10 := by nlinarith
  have a0 : 0≤a := sqrt_nonneg _; have asq : a^2=34-2*d := sq_sqrt (by linarith)
  have al : 5<a := by nlinarith
  have au : a<51/10 := by nlinarith
  have b0 : 0≤b := sqrt_nonneg _; have bs : b^2=34+2*d := sq_sqrt (by linarith)
  have bu : b<66/10 := by nlinarith
  have c0 : 0≤c := sqrt_nonneg _; have cs : c^2=17+3*d-a-2*b := sq_sqrt (by linarith)
  have cl : 33/10<c := by nlinarith
  have ab : a*b=8*d := by
    have h : (a*b)^2=(8*d)^2 := by rw [mul_pow,asq,bs]; linear_combination -68*ds
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
    · exact h
    · nlinarith [mul_nonneg a0 b0]
  let u := (-1+d+a)/4; let v := (-1-d+b)/4
  let u' := (-1+d-a)/4; let v' := (-1-d-b)/4
  have ab2 : a*(d+1)=4*b := by
    apply mul_left_cancel₀ (show a≠0 by linarith)
    linear_combination (d+1)*asq-2*ds-4*ab
  have q : y^2-u*y+v=0 := by
    dsimp [y,u,v]; linear_combination (4*cs-ds-asq-2*ab2)/64
  let g := fun (d z : ℝ) => z^4+(1-d)/2*z^3-(3+d)/2*z^2+(2+d)*z-1
  have fact (z : ℝ) : g d z=(z^2-u*z+v)*(z^2-u'*z+v') := by
    dsimp [g,u,v,u',v']; linear_combination (z^2+2*z+1)*(-ds)/16+z^2*asq/16-z*ab/8+bs/16
  have fy : periodPoly y = 0 := by
    have e : periodPoly y=g d y*g (-d) y := by
      dsimp [periodPoly,g]; linear_combination (y^3+y^2-2*y)^2*ds/4
    rw [e,fact,q,zero_mul,zero_mul]
  let t := 2*π/17; have t0 : 0<t := by dsimp [t]; positivity
  have fx := cosine_root t (by dsimp [t]; ring) (by
    rw [←cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by dsimp [t]; linarith [pi_pos]) t0)
  have sm : t<2/5 := by dsimp [t]; linarith [pi_lt_d2]
  have lb : 9/5≤2*cos t := by
    nlinarith [one_sub_sq_div_two_le_cos (x := t),mul_pos (sub_pos.mpr sm) (by linarith : 0<2/5+t)]
  have same := unique_large lb (show 9 / 5 ≤ y by dsimp [y]; linarith) fx fy
  dsimp [t,y,c] at same; linarith

end Real
