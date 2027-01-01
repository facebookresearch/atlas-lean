/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real

/-- **Two widely separated odds classes have reciprocal variance peaks and four-way aliases.**
Give two independent bits the odds $rt$ and $t/r$, where $r,t>0$. Put $c=r+1/r$.
When $c>4$, the count variance peaks at two reciprocal tilts rather than at one.
Writing $h=t+1/t$, the peak is at $h=c-8/c$ and has value $c^2/(4(c^2-4))$.
Two tilts have equal variance exactly when their $h$ values are identical or satisfy
the additional fractional-linear relation below.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, considers independent bits whose coordinate
biases can differ. The peak locations and complete equal-variance alternatives for two widely
separated odds classes under a common tilt is proved here. -/
theorem two_odds_variance_modes (r : ℝ) (pr : 0 < r) :
    let c := r+1/r; let h := fun t : ℝ => t+1/t
    let V := fun t : ℝ => (r*t)/(1+r*t)^2+(t/r)/(1+t/r)^2
    4<c → let m := c-8/c; let z := (m+sqrt (m^2-4))/2; let M := c^2/(4*(c^2-4))
    1<z ∧ V z=M ∧ V (1/z)=M ∧ (∀ t>0,V t≤M ∧ (V t=M ↔ t=z ∨ t=1/z)) ∧
      ∀ s>0,∀ t>0,V s=V t ↔ h s=h t ∨ h t=(c^3-8*c-4*h s)/(c*h s+4) := by
  intro c h V big m z M
  have pc : 0<c := by linarith only [big]
  have pm : 2<m := by
    dsimp only [m]; apply (lt_sub_iff_add_lt).mpr; rw [add_comm,div_add',div_lt_iff₀ pc]
    · nlinarith only [mul_pos (sub_pos.mpr big) (by linarith only [pc] : 0<c+2)]
    · exact pc.ne'
  have rad : 0<m^2-4 := by nlinarith only [mul_pos (sub_pos.mpr pm) (by linarith only [pm] : 0<m+2)]
  have sq := sq_sqrt rad.le
  have pz : 1<z := by dsimp only [z]; linarith only [pm,sqrt_nonneg (m^2-4)]
  have zz : z^2-m*z+1=0 := by dsimp only [z]; linear_combination sq/4
  have pz' := zero_lt_one.trans pz
  have hz : h z=m := by dsimp only [h]; field_simp [pz'.ne']; linear_combination zz
  have positive t (pt : 0<t) : 0<h t := add_pos pt (one_div_pos.mpr pt)
  let F := fun x : ℝ => (c*x+4)/(x+c)^2
  have form t (pt : 0<t) : V t=F (h t) := by
    have p1 : 0<1+r*t := by positivity
    have p2 : 0<1+t/r := by positivity
    have den : h t+c=(1+r*t)*(1+t/r)/t := by dsimp only [h,c]; field_simp; ring
    dsimp only [F]; rw [den]; dsimp only [V,c,h]; field_simp [pr.ne',pt.ne',p1.ne',p2.ne']; ring
  have pM : 0<c^2-4 := by
    nlinarith only [mul_pos (by linarith only [big] : 0<c-2) (by linarith only [big] : 0<c+2)]
  have gap t (pt : 0<t) : M-V t=(c*(h t-m))^2/(4*(c^2-4)*(h t+c)^2) := by
    rw [form t pt]; dsimp only [M,F,m]
    field_simp [pc.ne',pM.ne',(add_pos (positive t pt) pc).ne']; ring
  have peaks t (pt : 0<t) : V t≤M ∧ (V t=M ↔ t=z ∨ t=1/z) := by
    have pos : 0<4*(c^2-4)*(h t+c)^2 := by have := add_pos (positive t pt) pc; positivity
    have eq := gap t pt; refine ⟨by linarith only [eq,div_nonneg (sq_nonneg (c*(h t-m))) pos.le],?_⟩
    have roots : h t=m ↔ t=z ∨ t=1/z := by
      have fact : t*z*(h t-h z)=(t-z)*(t*z-1) := by dsimp only [h]; field_simp; ring
      rw [←hz]; constructor
      · intro e; rw [e,sub_self,mul_zero] at fact
        rcases mul_eq_zero.mp fact.symm with l|r
        · exact Or.inl (sub_eq_zero.mp l)
        · exact Or.inr ((eq_div_iff pz'.ne').mpr (sub_eq_zero.mp r))
      · rintro (rfl|rfl); · rfl
        dsimp only [h]; field_simp; ring
    rw [←roots]; constructor
    · intro same; rw [same,sub_self] at eq
      have v := (div_eq_zero_iff.mp eq.symm).resolve_right pos.ne'
      exact sub_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero_iff.mp v)).resolve_left pc.ne')
    · intro same; rw [same,sub_self,mul_zero,zero_pow (by decide : 2≠0),zero_div] at eq
      linarith only [eq]
  refine ⟨pz,(peaks z pz').2.mpr (Or.inl rfl),
    (peaks _ (one_div_pos.mpr pz')).2.mpr (Or.inr rfl),peaks,?_⟩
  intro s ps t pt; rw [form s ps,form t pt]
  have f : (c*h s+4)*(h t+c)^2-(c*h t+4)*(h s+c)^2=
      (h t-h s)*((c*h s+4)*h t-(c^3-8*c-4*h s)) := by ring
  have d : 0<c*h s+4 := by have := positive s ps; positivity
  dsimp only [F]; rw [div_eq_div_iff (pow_ne_zero 2 (add_pos (positive s ps) pc).ne')
    (pow_ne_zero 2 (add_pos (positive t pt) pc).ne'),←sub_eq_zero,f,mul_eq_zero,eq_div_iff d.ne']
  constructor <;> rintro (l|r)
  · left; linarith only [l]
  · right; linarith only [r]
  · left; linarith only [l]
  · right; linarith only [r]

end MathlibExt.Probability
