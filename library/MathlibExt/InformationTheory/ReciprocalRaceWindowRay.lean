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

/-- **A balanced exponential race leaves a sharp ray of rate contrasts at two window widths.**
Each clock in a pair is slow or fast, with fast-to-slow rate ratio $r>1$. Conditional on the
types the waits are independent exponentials. Let $c=r+1/r-2$, let $p>0$ be the probability
of unlike types, and use two distinct widths. The meter reads $M(t)=b+g\Pr(T_1\le tT_2)$
with unknown gain $g>0$ and offset $b$. At width $x=t+1/t+2$ ($t>1$), the odd contrast
$(M(t)-M(1/t))(t+1)/(t-1)$ equals $g-h/(x+c)$, and the even contrast
$(M(t)+M(1/t)-2M(1))/(x-4)$ equals $j/(x+c)$. Here $h=gpc$ and $j$ is proportional to the
imbalance between the two unlike orientations. Two widths identify all four coefficients if
$j\ne0$. In the balanced case, the possible rate contrasts form a closed ray with an explicit
positive endpoint: there is no upper bound even when both windows are measured exactly.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.1, p. 660, considers exponential observations.
Proved here: the orientation-dependent identifiability boundary for two reciprocal windows.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem reciprocal_race_window_ray (x y c g h j : ℝ) (xp : 0 < x) (xy : x < y)
    (cp : 0 < c) (gp : 0 < g) (hp : 0 < h) (cap : h ≤ g * c) :
    let F := fun c g h j z : ℝ => (g-h/(z+c),j/(z+c))
    let fit := fun C G H J : ℝ => F C G H J x=F c g h j x ∧ F C G H J y=F c g h j y
    let d := (x+c)*(y+c); let k := g*d-h*(x+y+c); let lo := h*x*y/k
    (j≠0 → ∀ C>0,∀ G H J,fit C G H J ↔ C=c ∧ G=g ∧ H=h ∧ J=j) ∧
      (j=0 → 0<lo ∧ ∀ C : ℝ,(∃ G>0,∃ H>0,H≤G*C ∧ fit C G H 0) ↔ lo≤C) := by
  intro F fit d k lo; have yp := xp.trans xy
  have dp : 0<d := mul_pos (add_pos xp cp) (add_pos yp cp)
  have kp : 0<k := by
    have e : c*k-h*x*y=(g*c-h)*d := by dsimp only [k,d]; ring
    have pos := mul_pos (mul_pos hp xp) yp; apply pos_of_mul_pos_right (a:=c) _ cp.le
    linarith only [e,mul_nonneg (sub_nonneg.mpr cap) dp.le,pos]
  have lob : 0<lo := div_pos (mul_pos (mul_pos hp xp) yp) kp
  have solve C (Cp : 0<C) G H J (hit : fit C G H J) :
      H*d=h*(x+C)*(y+C) ∧ G*d=g*d+h*(C-c) ∧ J*(x+c)=j*(x+C) ∧ J*(y+c)=j*(y+C) := by
    obtain ⟨u,v⟩ := hit; dsimp only [F] at u v; simp only [Prod.mk.injEq] at u v
    obtain ⟨u,ux⟩ := u; obtain ⟨v,vy⟩ := v; field_simp at u v ux vy
    have a : H*d=h*(x+C)*(y+C) := by
      apply (mul_right_cancel₀ (sub_pos.mpr xy).ne'); dsimp only [d]
      linear_combination -(y+c)*(y+C)*u+(x+c)*(x+C)*v
    have b : G*d=g*d+h*(C-c) := by
      apply (mul_right_cancel₀ (add_pos xp Cp).ne'); dsimp only [d] at a ⊢
      linear_combination (y+c)*u+a
    exact ⟨a,b,by linear_combination ux,by linear_combination vy⟩
  constructor
  · intro non C Cp G H J; constructor
    · intro hit; obtain ⟨a,b,e,f⟩ := solve C Cp G H J hit
      have same : J=j := by apply mul_right_cancel₀ (sub_pos.mpr xy).ne'; linear_combination f-e
      rw [same] at e; have cc : C=c := by apply mul_left_cancel₀ non; linear_combination -e
      subst C; refine ⟨rfl,?_,?_,same⟩
      · apply mul_right_cancel₀ dp.ne'; linear_combination b
      · apply mul_right_cancel₀ dp.ne'; dsimp only [d] at a ⊢; linear_combination a
    · rintro ⟨rfl,rfl,rfl,rfl⟩; exact ⟨rfl,rfl⟩
  · rintro rfl; refine ⟨lob,?_⟩; intro C; constructor
    · rintro ⟨G,Gp,H,Hp,l,hit⟩; have Cp := pos_of_mul_pos_right (Hp.trans_le l) Gp.le
      obtain ⟨a,b,_,_⟩ := solve C Cp G H 0 hit; apply (div_le_iff₀ kp).mpr
      dsimp only [k,d] at *; nlinarith only [mul_le_mul_of_nonneg_right l dp.le,a,
        congrArg (fun s : ℝ => C*s) b]
    · intro le; have Cp := lob.trans_le le; let G := (g*d+h*(C-c))/d
      let H := h*(x+C)*(y+C)/d; have a : H*d=h*(x+C)*(y+C) := div_mul_cancel₀ _ dp.ne'
      have b : G*d=g*d+h*(C-c) := div_mul_cancel₀ _ dp.ne'
      have Hp : 0<H := div_pos (mul_pos (mul_pos hp (add_pos xp Cp)) (add_pos yp Cp)) dp
      have l : H≤G*C := by
        apply (mul_le_mul_iff_left₀ dp).mp; have e := (div_le_iff₀ kp).mp le
        dsimp only [k,d] at e a b ⊢; nlinarith only [e,a,congrArg (fun s : ℝ => C*s) b]
      refine ⟨G,pos_of_mul_pos_left (Hp.trans_le l) Cp.le,H,Hp,l,?_⟩
      dsimp only [fit,F,G,H,d]; simp only [zero_div,Prod.mk.injEq,and_true]
      constructor <;> field_simp <;> ring

end InformationTheory
