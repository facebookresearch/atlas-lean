/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

namespace InformationTheory
open Real Set MeasureTheory

/-- **Two semicircle bits in perpendicular directions maximize joint Cauchy information.**
In the uniform angle $2\arctan X$ of a standard Cauchy reading, the location and log-scale
scores are the two coordinates of a rotating unit vector, up to signs and ordering. A bit
reports membership in an arc centered at angle $a$ with half-width $h\in(0,\pi)$. Its success
probability is $h/\pi$. Use the two arc designs on independent Cauchy observations, measuring
Fisher information per observation, with design fractions $w,1-w$.
The information determinant is at most $4/\pi^4$. Equality requires and suffices
that both arcs are semicircles, their score directions are orthogonal, and $w=1/2$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.46(a), p. 184, asks about Fisher information after processing.
Proved here: arc-bit information and the exact determinant-optimal two-design split.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem cauchy_two_arc_bit_design (a b h k w : ℝ) (hh : h ∈ Ioo 0 π)
    (hk : k ∈ Ioo 0 π) (hw : w ∈ Icc 0 1) :
    let u := fun a h : ℝ => (∫ t in a-h..a+h,cos t)/(2*π)
    let v := fun a h : ℝ => (∫ t in a-h..a+h,sin t)/(2*π)
    let p := fun h : ℝ => h/π*(1-h/π)
    let T := fun x y : ℝ => w*(u a h*x+v a h*y)^2/p h+(1-w)*(u b k*x+v b k*y)^2/p k
    let D := T 1 0*T 0 1-((T 1 1-T 1 0-T 0 1)/2)^2
    let J := fun h : ℝ => (sin h)^2/(h*(π-h))
    D=w*(1-w)*J h*J k*(sin (b-a))^2 ∧ D≤4/π^4 ∧
      (D=4/π^4 ↔ w=1/2 ∧ h=π/2 ∧ k=π/2 ∧ cos (b-a)=0) := by
  intro u v p T D J; have pi := Real.pi_pos
  have ux q t : u q t=cos q*sin t/π := by dsimp only [u]; rw [integral_cos,sin_add,sin_sub]; ring
  have vx q t : v q t=sin q*sin t/π := by dsimp only [v]; rw [integral_sin,cos_add,cos_sub]; ring
  have denom t (ht : t∈Ioo (0:ℝ) π) : 0<p t :=
    mul_pos (div_pos ht.1 pi) (sub_pos.mpr ((div_lt_one pi).mpr ht.2))
  have formula : D=w*(1-w)*J h*J k*(sin (b-a))^2 := by
    dsimp only [D,T,J]; rw [ux,vx,ux,vx,sin_sub]; dsimp only [p]
    field_simp [hh.1.ne',hk.1.ne',(sub_pos.mpr hh.2).ne',(sub_pos.mpr hk.2).ne',pi.ne']; ring
  let M := 4/π^2; have mp : 0<M := by dsimp only [M]; positivity
  have jp t (ht : t∈Ioo (0:ℝ) π) : 0<J t :=
    div_pos (sq_pos_of_pos (sin_pos_of_pos_of_lt_pi ht.1 ht.2))
      (mul_pos ht.1 (sub_pos.mpr ht.2))
  have half : J (π/2)=M := by dsimp only [J,M]; rw [sin_pi_div_two]; field_simp; ring
  have small t (tp : 0<t) (lt : t<π/2) : J t<M := by
    have z := Real.mul_lt_sin (sub_pos.mpr lt) (by linarith only [tp] : π/2-t<π/2)
    rw [sin_sub,sin_pi_div_two,cos_pi_div_two] at z
    have q : π-2*t<π*cos t := by field_simp at z; linarith only [z]
    have s := (sq_lt_sq₀ (by linarith only [lt] : 0≤π-2*t)
      (by linarith only [lt,q] : 0≤π*cos t)).mpr q
    dsimp only [J,M]
    rw [div_lt_div_iff₀ (mul_pos tp (by linarith only [pi,lt])) (sq_pos_of_pos pi)]
    nlinarith only [s,congrArg (fun x : ℝ => π^2*x) (sin_sq_add_cos_sq t)]
  have strict t (ht : t∈Ioo (0:ℝ) π) (ne : t≠π/2) : J t<M := by
    rcases lt_or_gt_of_ne ne with lo|hi
    · exact small t ht.1 lo
    · have s := small (π-t) (sub_pos.mpr ht.2) (by linarith only [hi]); dsimp only [J] at s ⊢
      simpa only [sin_pi_sub,sub_sub_cancel,mul_comm] using s
  have bounds t (ht : t∈Ioo (0:ℝ) π) : J t≤M := by
    by_cases e : t=π/2
    · rw [e,half]
    · exact (strict t ht e).le
  have wp : 0≤w*(1-w) := mul_nonneg hw.1 (sub_nonneg.mpr hw.2)
  have wt : w*(1-w)≤1/4 := by nlinarith only [sq_nonneg (w-1/2)]
  have sn : (sin (b-a))^2≤1 := by linarith only [sin_sq_add_cos_sq (b-a),sq_nonneg (cos (b-a))]
  have jh := jp h hh; have jk := jp k hk
  have scaled : (1/4:ℝ)*M*M=4/π^4 := by dsimp only [M]; field_simp
  have first : D≤w*(1-w)*J h*J k := by rw [formula]; exact mul_le_of_le_one_right (by positivity) sn
  have wb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right wt jh.le) jk.le
  have a₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (bounds h hh) (by norm_num : (0:ℝ)≤1/4)) jk.le
  have a₂ := mul_le_mul_of_nonneg_left (bounds k hk) (by positivity : 0≤(1/4:ℝ)*M)
  refine ⟨formula,(first.trans (wb.trans (a₁.trans a₂))).trans_eq scaled,⟨?_,?_⟩⟩
  · intro eq; rw [←scaled] at eq
    have e₂ := le_antisymm a₂ (eq ▸ first.trans (wb.trans a₁))
    have ke := mul_left_cancel₀ (by positivity : (1/4:ℝ)*M≠0) e₂
    have k₀ : k=π/2 := by by_contra ne; exact (strict _ hk ne).ne ke
    have e₁ := le_antisymm a₁ (by linarith only [eq,first,wb,e₂])
    have he := mul_right_cancel₀ jk.ne' e₁
    have h₀ : h=π/2 := by by_contra ne; linarith only [strict _ hh ne,he]
    have ew := le_antisymm wb (by linarith only [eq,first,e₁,e₂])
    have we := mul_right_cancel₀ jh.ne' (mul_right_cancel₀ jk.ne' ew)
    have w₀ : w=1/2 := by nlinarith only [we,sq_nonneg (w-1/2)]
    have z := eq; rw [formula,h₀,k₀,w₀,half] at z
    have sx : (sin (b-a))^2=1 := by
      field_simp [mp.ne'] at z
      nlinarith only [z,mul_pos mp mp,sq_nonneg (cos (b-a)),sin_sq_add_cos_sq (b-a)]
    exact ⟨w₀,h₀,k₀,by nlinarith only [sx,sin_sq_add_cos_sq (b-a),sq_nonneg (cos (b-a))]⟩
  · rintro ⟨rfl,rfl,rfl,c⟩
    rw [formula,half,←scaled,
      show (sin (b-a))^2=1 by nlinarith only [c,sin_sq_add_cos_sq (b-a)]]; ring

end InformationTheory
