/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **An unlabelled audit of erased within-group agreements has a two-source ambiguity.**
Two biased sign groups have known masses $a>b$ and positive contrasts strictly below
one. A third group is balanced. The group masses are $a,b,1-a-b$ with $a>b>0$ and
$a+b\le1$. Take two independent draws of (group, sign) from this law and independently flip
both signs together with probability $1/2$, before censoring by group.
Between-group cells fix the bias product $k$. Assume $0 < k < b/a$.
Audit same-sign pairs in the missing within-group block without a group tag.
After subtracting the known baseline and
rescaling, the audit spans a half-open interval. The only possible second fit swaps
the *mass-weighted* biases, not the groups. It is admissible exactly in the stated
interior regime away from the unique minimum.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(b), p. 38, considers two independent samples. The
aggregate audit ambiguity after a fair shared reversal is proved here. -/
theorem unlabelled_group_agreement_audit (a b k : ℝ) (pb : 0 < b) (ba : b < a)
    (pk : 0 < k) (room : k < b / a) :
    let fits := fun u v : ℝ => u∈Ioo (0:ℝ) 1 ∧ v∈Ioo (0:ℝ) 1 ∧ u*v=k
    let J := fun u v : ℝ => (a*u)^2+(b*v)^2
    (∀ d : ℝ,(∃ u v,fits u v ∧ J u v=d) ↔ d∈Ico (2*a*b*k) (a^2+(b*k)^2)) ∧
      ∀ u v : ℝ,fits u v →
        (∀ U V : ℝ,fits U V → (J U V=J u v ↔
          (U=u ∧ V=v) ∨ (a*U=b*v ∧ b*V=a*u))) ∧
        ((∃ U V,fits U V ∧ J U V=J u v ∧ U≠u) ↔ a*u<b ∧ a*u≠b*v) := by
  intro fits J; have pa := pb.trans ba; have ka := (lt_div_iff₀ pa).mp room
  have k1 : k<1 := room.trans ((div_lt_one pa).mpr ba)
  let h := sqrt (b*k/a)
  have ph : 0<h := sqrt_pos.mpr (div_pos (mul_pos pb pk) pa)
  have sq : h^2=b*k/a := sq_sqrt (div_pos (mul_pos pb pk) pa).le
  have root : a*h^2=b*k := by rw [sq]; field_simp
  have hk : k<h := by
    apply (sq_lt_sq₀ pk.le ph.le).mp; rw [sq,lt_div_iff₀ pa]
    nlinarith only [mul_lt_mul_of_pos_left ka pk]
  have h1 : h<1 := by
    apply (sq_lt_sq₀ ph.le (by norm_num : (0:ℝ)≤1)).mp; rw [sq,div_lt_iff₀ pa]
    nlinarith only [mul_lt_mul_of_pos_left k1 pb,ba]
  let W := fun u => J u (k/u)
  have low : W h=2*a*b*k := by
    have rel : a*h=b*(k/h) := by field_simp; linarith only [root]
    dsimp only [W,J]; rw [←rel]; linear_combination 2*a*root
  have high : W 1=a^2+(b*k)^2 := by simp [W,J]
  constructor
  · intro d; constructor
    · rintro ⟨u,v,⟨hu,hv,pr⟩,rfl⟩; dsimp only [J]; rw [←pr]
      refine ⟨by nlinarith only [sq_nonneg (a*u-b*v)],?_⟩
      have pos := mul_pos (sub_pos.mpr ((sq_lt_sq₀ hu.1.le (by norm_num : (0:ℝ)≤1)).mpr hu.2))
        (sub_pos.mpr ((sq_lt_sq₀ (mul_pos pb hv.1).le pa.le).mpr
          ((mul_lt_of_lt_one_right pb hv.2).trans ba)))
      nlinarith only [pos]
    · intro hd
      have cont : ContinuousOn W (Icc h 1) := by
        intro x hx; dsimp only [W,J]; fun_prop (disch := exact (ph.trans_le hx.1).ne')
      obtain ⟨x,hx,found⟩ := intermediate_value_Icc h1.le cont (show d∈Icc (W h) (W 1) by
        rw [low,high]; exact ⟨hd.1,hd.2.le⟩)
      have px := ph.trans_le hx.1
      have x1 : x<1 := lt_of_le_of_ne hx.2 (by
        rintro rfl; exact hd.2.ne (found.symm.trans high))
      exact ⟨x,k/x,⟨⟨px,x1⟩,⟨div_pos pk px,(div_lt_one px).mpr (hk.trans_le hx.1)⟩,
        by field_simp⟩,found⟩
  · rintro u v ⟨hu,hv,pr⟩
    have same U V (alt : fits U V) : J U V=J u v ↔ (U=u ∧ V=v) ∨ (a*U=b*v ∧ b*V=a*u) := by
      obtain ⟨pU,pV,cond⟩ := alt; constructor
      · intro e; dsimp only [J] at e
        have prod : (a*U)*(b*V)=(a*u)*(b*v) := by linear_combination a*b*(cond-pr)
        have nn1 := add_pos (mul_pos pa pU.1) (mul_pos pb pV.1)
        have nn2 := add_pos (mul_pos pa hu.1) (mul_pos pb hv.1)
        have sum := (sq_eq_sq₀ nn1.le nn2.le).mp (show (a*U+b*V)^2=(a*u+b*v)^2 by
          linear_combination e+2*prod)
        have quad : (a*U-a*u)*(a*U-b*v)=0 := by linear_combination (a*U)*sum-prod
        rcases mul_eq_zero.mp quad with r|r
        · have eq := mul_left_cancel₀ pa.ne' (sub_eq_zero.mp r); subst U
          exact Or.inl ⟨rfl,mul_left_cancel₀ pb.ne' (by linarith only [sum])⟩
        · exact Or.inr ⟨sub_eq_zero.mp r,by linarith only [sum,r]⟩
      · rintro (⟨rfl,rfl⟩|⟨left,right⟩)
        · rfl
        · dsimp only [J]; rw [left,right]; ring
    refine ⟨same,?_⟩; constructor
    · rintro ⟨U,V,fit,j,ne⟩; rcases (same _ _ fit).mp j with equal|⟨l,r⟩
      · exact (ne equal.1).elim
      · rw [←r]; exact ⟨mul_lt_of_lt_one_right pb fit.2.1.2,
          fun e => ne (mul_left_cancel₀ pa.ne' (by linarith only [l,r,e]))⟩
    · rintro ⟨inter,distinct⟩
      let U := b*v/a; let V := a*u/b
      have L : a*U=b*v := by dsimp [U]; field_simp
      have R : b*V=a*u := by dsimp [V]; field_simp
      have fit : fits U V := ⟨⟨div_pos (mul_pos pb hv.1) pa,
          (div_lt_one pa).mpr ((mul_lt_of_lt_one_right pb hv.2).trans ba)⟩,
        ⟨div_pos (mul_pos pa hu.1) pb,(div_lt_one pb).mpr inter⟩,
        by dsimp [U,V]; field_simp; linear_combination pr⟩
      exact ⟨U,V,fit,(same U V fit).mpr (Or.inr ⟨L,R⟩),fun e => distinct (e ▸ L)⟩

end MathlibExt.Probability
