/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Anonymous variation increments under repeated odds tilts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan defines statistical difference through events. This
unlabelled binary odds-tilt experiment and its mirror ambiguities are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.AnonymousOddsStepVariation

/-- **Consecutive binary variation distances under the same multiplicative odds tilt.**
The success odds start at $z>0$ and advance to $rz,r^2z$ with $r>1$. For binary
laws the variation distance is the absolute change in their success probability.
Both increments are multiplied by the same positive register gain $g$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan defines statistical difference by the largest
event-probability discrepancy. These two controlled binary-law comparisons are defined here. -/
noncomputable def steps (r g z : ℝ) :=
  (g*(r-1)*z/((1+z)*(1+r*z)),g*(r-1)*(r*z)/((1+r*z)*(1+r^2*z)))

private noncomputable def ratio (r z : ℝ) := r*(1+z)/(1+r^2*z)
private noncomputable def shape (r z : ℝ) := ratio r z+1/ratio r z

private theorem invariants (r g z : ℝ) (pr : 1 < r) (pg : 0 < g) (pz : 0 < z) :
    let a := steps r g z
    a.2/a.1+a.1/a.2=shape r z ∧
      a.1+a.2=g*(r^2+1)/(r^2-1)-(g*r/(r^2-1))*shape r z := by
  intro a; have pos := zero_lt_one.trans pr; have d := sub_pos.mpr pr
  have k : 0<ratio r z := div_pos (by positivity) (by positivity)
  have a1 : 0<a.1 := div_pos (by positivity) (by positivity)
  have a2 : 0<a.2 := div_pos (by positivity) (by positivity)
  have rel : a.2=ratio r z*a.1 := by dsimp only [a,steps,ratio]; field_simp
  have rr : r^2-1≠0 := by nlinarith only [mul_pos d (show 0<r+1 by linarith)]
  constructor
  · dsimp only [shape]; rw [rel]; field_simp
  · dsimp only [a,steps,shape,ratio]; field_simp [rr]; ring

/-- **Two distinct anonymous shapes fix the tilt and gain but not the direction of each site.**
Assume positive odds and gains, tilt factors greater than one, and two reference
sites whose symmetrized increment ratios differ. Equal unordered observations at
every site force equal tilts and gains. Each starting odds then either agrees or
reflects through the midpoint on the log-odds scale, $r^2zZ=1$, independently at
each site. In contrast, all centered sites can give the same two readings for
every tilt greater than one by changing the gain.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan defines variation distance for finite laws. The two-shape
calibration and the exact sitewise reflection ambiguity are derived here. -/
theorem calibrate {I : Type*} (r R g G : ℝ) (z Z : I → ℝ) (i j : I)
    (tilt : 1 < r ∧ 1 < R) (gain : 0 < g ∧ 0 < G) (pos : ∀ i, 0 < z i ∧ 0 < Z i) :
    let k := fun u v : ℝ ↦ u*(1+v)/(1+u^2*v)
    let S := fun u v ↦ k u v+1/k u v
    (S r (z i)≠S r (z j) → ((∀ n,let a := steps r g (z n); let b := steps R G (Z n)
        a=b ∨ a=(b.2,b.1)) ↔ r=R ∧ g=G ∧ ∀ n,z n=Z n ∨ r^2*z n*Z n=1)) ∧
      ∀ u : ℝ,1<u → steps u ((u+1)/(u-1)) (1/u)=(1/2,1/2) := by
  intro k S; have pr := zero_lt_one.trans tilt.1; have pR := zero_lt_one.trans tilt.2
  have big (a : ℝ) (h : 1<a) : 0<a^2-1 := by
    nlinarith only [mul_pos (sub_pos.mpr h) (show 0<a+1 by linarith)]
  constructor
  · intro diff; change shape r (z i)≠shape r (z j) at diff; constructor
    · intro obs
      let A := g*(r^2+1)/(r^2-1); let B := g*r/(r^2-1)
      let a := G*(R^2+1)/(R^2-1); let b := G*R/(R^2-1)
      have equal n : shape r (z n)=shape R (Z n) ∧ A-B*shape r (z n)=a-b*shape r (z n) := by
        obtain ⟨h,t⟩ := invariants r g (z n) tilt.1 gain.1 (pos n).1
        obtain ⟨H,T⟩ := invariants R G (Z n) tilt.2 gain.2 (pos n).2
        change _=A-B*shape r (z n) at t; change _=a-b*shape R (Z n) at T
        rcases obs n with eq|eq <;> rw [eq] at h t
        · have e := h.symm.trans H; exact ⟨e,by rw [e] at t ⊢; linarith only [t,T]⟩
        · change _+_=shape r (z n) at h
          have e : shape r (z n)=shape R (Z n) := h.symm.trans ((add_comm ..).trans H)
          dsimp only at t; rw [e] at t; exact ⟨e,by rw [e]; linarith only [t,T]⟩
      have slope : B=b := by
        apply mul_right_cancel₀ (sub_ne_zero.mpr diff)
        linear_combination (equal j).2-(equal i).2
      have intercept : A=a := by have v := (equal i).2; rw [slope] at v; linarith only [v]
      have pB : 0<B := div_pos (mul_pos gain.1 pr) (big r tilt.1)
      have zA : A*r=B*(r^2+1) := by dsimp only [A,B]; ring
      have za : a*R=b*(R^2+1) := by dsimp only [a,b]; ring
      rw [←intercept,←slope] at za
      have fact : B*((r-R)*(r*R-1))=0 := by linear_combination r*za-R*zA
      have non : r*R-1≠0 := (sub_pos.mpr (one_lt_mul_of_lt_of_le tilt.1 tilt.2.le)).ne'
      have eq := sub_eq_zero.mp ((mul_eq_zero.mp
        ((mul_eq_zero.mp fact).resolve_left pB.ne')).resolve_right non)
      subst R
      have gg : g=G := by
        dsimp only [B,b] at slope
        exact mul_right_cancel₀ pr.ne' ((div_left_inj₀ (big r tilt.1).ne').mp slope)
      refine ⟨rfl,gg,?_⟩; intro n
      let x := ratio r (z n); let y := ratio r (Z n)
      have zp := (pos n).1; have Zp := (pos n).2
      have px : 0<x := div_pos (by positivity) (by positivity)
      have py : 0<y := div_pos (by positivity) (by positivity)
      have h := (equal n).1; change x+1/x=y+1/y at h; field_simp [px.ne',py.ne'] at h
      have zero : (x-y)*(x*y-1)=0 := by linear_combination h
      rcases mul_eq_zero.mp zero with e|e
      · left; have t := sub_eq_zero.mp e; dsimp only [x,y,ratio] at t
        have z0 := (pos n).1; have Z0 := (pos n).2
        field_simp at t; apply mul_left_cancel₀ (big r tilt.1).ne'; linear_combination -t
      · right; dsimp only [x,y,ratio] at e; have z0 := (pos n).1; have Z0 := (pos n).2
        field_simp at e; apply mul_left_cancel₀ (big r tilt.1).ne'; linear_combination -e
    · rintro ⟨rfl,rfl,h⟩ n; rcases h n with same|mirror
      · rw [same]; exact .inl rfl
      · right; have zz := (pos n).1; have zZ := (pos n).2
        have inv : Z n=1/(r^2*z n) := (eq_div_iff (mul_pos (sq_pos_of_pos pr) zz).ne').mpr
          (by linear_combination mirror)
        rw [inv]; apply Prod.ext <;> dsimp [steps] <;> field_simp <;> ring
  · intro u hu; have p := zero_lt_one.trans hu; have d := sub_pos.mpr hu
    apply Prod.ext <;> dsimp [steps] <;> field_simp <;> ring

end MathlibExt.Probability.AnonymousOddsStepVariation
