/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **One mean repeat distance disentangles two uniform widths and latent scale reuse.**
Let $0<a<b$. Draw the first radius: $a$ with probability $0<p<1$, otherwise $b$. The second
radius reuses it, independently, with probability $0\le r\le1$; otherwise it is drawn
independently from the same law. Given the radii the errors are independent centered uniforms on
their respective intervals. Two scaled single-error moments, the scaled repeat
magnitude product, and mean absolute repeat difference identify both radii, mixture
mass and reuse whenever $r<1$. At complete reuse a continuum of widths is invisible.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, uses product sampling. The partial scale-reuse
inverse for repeated uniform errors is proved here. -/
theorem reuse_uniform_width_inverse :
    let valid := fun a b p : ℝ => 0<a ∧ a<b ∧ p∈Ioo (0:ℝ) 1
    let read := fun a b p r : ℝ =>
      let m := p*a+(1-p)*b; let s := p*a^2+(1-p)*b^2
      let d := b/2+a^2/(6*b)
      (m,s,r*s+(1-r)*m^2,r*(2*m/3)+(1-r)*(p^2*2*a/3+(1-p)^2*2*b/3+2*p*(1-p)*d))
    (∀ a b p r A B P R : ℝ,valid a b p → valid A B P → r∈Ico (0:ℝ) 1 →
      (read a b p r=read A B P R ↔ a=A ∧ b=B ∧ p=P ∧ r=R)) ∧
      ∀ a∈Ioo (0:ℝ) 1,let b := 1+1/(1-a); let p := (b-1)/(b-a)
        valid a b p ∧ read a b p 1=(1,2,2,2/3) := by
  intro valid read
  let m := fun a b p : ℝ => p*a+(1-p)*b
  let v := fun a b p : ℝ => p*(1-p)*(b-a)^2
  have form a b p r (ok : valid a b p) : read a b p r=
      (m a b p,v a b p+(m a b p)^2,(m a b p)^2+r*v a b p,
        2*m a b p/3+(1-r)*v a b p/(3*b)) := by
    have pb := ok.1.trans ok.2.1; dsimp only [read,m,v]; simp only [Prod.mk.injEq]
    refine ⟨True.intro,?_,?_,?_⟩ <;> field_simp <;> ring
  constructor
  · intro a b p r A B P R ok alt reuse; rw [form _ _ _ _ ok,form _ _ _ _ alt]
    constructor
    · intro eq
      obtain ⟨one,two,three,four⟩ := (show _ ∧ _ ∧ _ ∧ _ by simpa only [Prod.mk.injEq] using eq)
      rw [←one] at two three four; have V : v a b p=v A B P := by linarith only [two]
      rw [←V] at three four
      have pos : 0<v a b p := mul_pos (mul_pos ok.2.2.1 (sub_pos.mpr ok.2.2.2))
        (sq_pos_of_pos (sub_pos.mpr ok.2.1))
      have rr : r=R := mul_right_cancel₀ pos.ne' (by linarith only [three]); rw [←rr] at four
      have gap := mul_pos (sub_pos.mpr reuse.2) pos
      have bpos := ok.1.trans ok.2.1; have Bpos := alt.1.trans alt.2.1
      have den : b=B := by
        have f : (1-r)*v a b p/(3*b)=(1-r)*v a b p/(3*B) := by linarith only [four]
        have h := (div_eq_div_iff (mul_pos (by norm_num : (0:ℝ)<3) bpos).ne'
          (mul_pos (by norm_num : (0:ℝ)<3) Bpos).ne').mp f
        exact mul_left_cancel₀ gap.ne' (by linarith only [h])
      subst B
      have prod x k : v x b k=(b-m x b k)*(m x b k-x) := by dsimp only [v,m]; ring
      rw [prod,prod,←one] at V
      have non : 0<b-m a b p := by
        dsimp only [m]; nlinarith only [mul_pos ok.2.2.1 (sub_pos.mpr ok.2.1)]
      have lo := mul_left_cancel₀ non.ne' V; have aa : a=A := by linarith only [lo]
      subst A
      have pp : p=P := mul_right_cancel₀ (sub_pos.mpr ok.2.1).ne' (by
        dsimp only [m] at one; linarith only [one])
      exact ⟨rfl,rfl,pp,rr⟩
    · rintro ⟨rfl,rfl,rfl,rfl⟩; rfl
  · intro a ha b p; have sub := sub_pos.mpr ha.2
    have hi : 1<b := by dsimp only [b]; linarith only [one_div_pos.mpr sub]
    have ab := ha.2.trans hi
    have ok : valid a b p := ⟨ha.1,ab,div_pos (sub_pos.mpr hi) (sub_pos.mpr ab),
      (div_lt_one (sub_pos.mpr ab)).mpr (by linarith only [ha.2])⟩
    have mean : m a b p=1 := by dsimp only [m,p]; field_simp [(sub_pos.mpr ab).ne']; ring
    have var : v a b p=1 := by
      calc v a b p = (b-m a b p)*(m a b p-a) := by dsimp only [m,v]; ring
           _ = 1 := by rw [mean]; dsimp only [b]; field_simp; ring
    refine ⟨ok,?_⟩; rw [form _ _ _ _ ok,mean,var]; norm_num

end MathlibExt.Probability
