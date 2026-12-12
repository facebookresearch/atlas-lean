/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

/-- **Two zero-covariance tilts determine all three site masses.**
For $a,b,c>0$ with $a+b+c=1$, give the three sites weights proportional to
$a,bt,ct^2$ at tilt $t>0$. For two known
score profiles write $A,B,C$ for their pairwise products of differences on site pairs
01, 02, 12. Suppose $A,C>0$ but $B<0$. Observing two distinct positive tilts $l,h$ at
which covariance vanishes identifies the two mass ratios, hence all normalized masses.
A candidate fits the two observations exactly when those two ratios agree. The result
uses the locations of the zeros, not the magnitudes of any covariance reading.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 1.13, p. 27, gives the centered moment formula for variance
on the cube. The recovery of three site masses from two zero-covariance tilts is proved here. -/
theorem three_site_covariance_turns (x y : Fin 3 → ℝ) (l h : ℝ) (pl : 0 < l) (lh : l < h) :
    let A := (x 0-x 1)*(y 0-y 1); let B := (x 0-x 2)*(y 0-y 2)
    let C := (x 1-x 2)*(y 1-y 2)
    let w := fun a b c t : ℝ => (![a,b*t,c*t^2] : Fin 3 → ℝ)
    let cov := fun a b c t => let p := w a b c t; let s := ∑ i,p i
      (∑ i,p i*x i*y i)/s-((∑ i,p i*x i)/s)*((∑ i,p i*y i)/s)
    0<A → B<0 → 0<C → let u := -C*(l+h)/B; let v := C*l*h/A
    ∀ a b c : ℝ,0<a → 0<b → 0<c → a+b+c=1 →
      ((cov a b c l=0 ∧ cov a b c h=0) ↔
        a=(1+1/u+1/v)⁻¹ ∧ b=(1+1/u+1/v)⁻¹/u ∧ c=(1+1/u+1/v)⁻¹/v) := by
  intro A B C w cov pA nB pC u v a b c pa pb pc total
  have ph := pl.trans lh
  have pu : 0<u :=
    div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos pC) (add_pos pl ph)) nB
  have pv : 0<v := div_pos (mul_pos (mul_pos pC pl) ph) pA
  have mass : 0<1+1/u+1/v := by positivity
  have zero t (pt : 0<t) : cov a b c t=0 ↔ a*b*A+a*c*B*t+b*c*C*t^2=0 := by
    have s : 0<a+b*t+c*t^2 := by positivity
    have z : cov a b c t*(a+b*t+c*t^2)^2=t*(a*b*A+a*c*B*t+b*c*C*t^2) := by
      dsimp only [cov,w,A,B,C]; simp [Fin.sum_univ_succ]; field_simp [s.ne']; ring
    constructor
    · intro e; rw [e,zero_mul] at z; exact (mul_eq_zero.mp z.symm).resolve_left pt.ne'
    · intro e; rw [e,mul_zero] at z; exact (mul_eq_zero.mp z).resolve_right (pow_ne_zero 2 s.ne')
  rw [zero _ pl,zero _ ph]; constructor
  · rintro ⟨i,j⟩; have sum : a*c*B+b*c*C*(l+h)=0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr lh.ne); linear_combination i-j
    have prod : a*b*A=b*c*C*l*h := by linear_combination i-l*sum
    have bu : b*u=a := by
      dsimp only [u]; field_simp [nB.ne]; apply mul_right_cancel₀ pc.ne'; linear_combination -sum
    have cv : c*v=a := by
      dsimp only [v]; field_simp [pA.ne']; apply mul_right_cancel₀ pb.ne'; linear_combination -prod
    have bb : b=a/u := (eq_div_iff pu.ne').mpr bu
    have cc : c=a/v := (eq_div_iff pv.ne').mpr cv
    rw [bb,cc] at total; have aa : a=(1+1/u+1/v)⁻¹ := by
      rw [←one_div,eq_div_iff mass.ne']; linear_combination total
    exact ⟨aa,aa ▸ bb,aa ▸ cc⟩
  · rintro ⟨aa,bb,cc⟩
    have bu : b*u=a := by rw [aa,bb,div_mul_cancel₀ _ pu.ne']
    have cv : c*v=a := by rw [aa,cc,div_mul_cancel₀ _ pv.ne']
    have s : a*c*B+b*c*C*(l+h)=0 := by
      dsimp only [u] at bu; field_simp [nB.ne] at bu; linear_combination -c*bu
    have p : a*b*A=b*c*C*l*h := by
      dsimp only [v] at cv; field_simp [pA.ne'] at cv; linear_combination -b*cv
    constructor
    · linear_combination p+l*s
    · linear_combination p+h*s

end MathlibExt.Probability
