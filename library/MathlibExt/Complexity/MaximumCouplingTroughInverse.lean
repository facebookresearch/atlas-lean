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
open Set

/-- **A two-crossing maximum defect identifies the widths and the two rank-coupling weights.**
Two positive uniform readings $aU$ and $bV$ have widths $0<a<b$. Here $U$ and $W$ are fresh
independent uniform $(0,1)$ variables, and a selector independent of them sets $V=U$, $V=1-U$ or
$V=W$ with probabilities $sz$, $s(1-z)$ and $1-s$, where $0<s\le1$ and $0<z<1$. The theorem
starts from the resulting CDF formula. If $az<b(1-z)<a$, the maximum CDF minus its independent
value is negative exactly between these two interior crossings. It has one strictly deepest
point throughout the common interior. The position and depth of that trough and the two
crossings recover both widths and both coupling weights.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, specifies independent draws from a finite
alphabet with positive masses. The mixture of three uniform-rank couplings and its crossing
inverse are proved here. -/
theorem maximum_coupling_trough_inverse (a b z s : ℝ) (pa : 0 < a) (ab : a < b)
    (pz : z ∈ Ioo (0 : ℝ) 1) (mass : s ∈ Ioc (0 : ℝ) 1) (order : a * z < b * (1 - z))
      (room : b * (1 - z) < a) :
    let l := a*z; let r := b*(1-z); let h := a*b/(a+b)
    let gap := fun x => s*z*x/b+s*(1-z)*max 0 (x/a+x/b-1)-s*x^2/(a*b)
    l<h ∧ h<r ∧ r<a ∧ (∀ x∈Ioo (0:ℝ) a,gap x<0 ↔ x∈Ioo l r) ∧
      (∀ x∈Ioo (0:ℝ) a,gap h≤gap x ∧ (gap h=gap x ↔ x=h)) ∧
        1/a=(r/h-1)/(r-l) ∧ 1/b=(1-l/h)/(r-l) ∧ z=l/a ∧ s= -gap h*a*b/(h*(h-l)) := by
  intro l r h gap; have ps := mass.1; have pb := pa.trans ab; have sum := add_pos pa pb
  have ph : 0<h := div_pos (mul_pos pa pb) sum; have pal : 0<l := mul_pos pa pz.1
  have hr : h<r := by
    apply (div_lt_iff₀ sum).mpr; dsimp only [r]; nlinarith only [mul_lt_mul_of_pos_left order pb]
  have lh : l<h := by
    apply (lt_div_iff₀ sum).mpr; dsimp only [l]; nlinarith only [mul_lt_mul_of_pos_left order pa]
  have scale := mul_pos pa pb; have root : h*(a+b)=a*b := div_mul_cancel₀ _ sum.ne'
  have piece x : gap x=(if x≤h then s*x*(l-x)/(a*b) else s*(a-x)*(x-r)/(a*b)) := by
    have den : (x/a+x/b-1)*(a*b)=(x-h)*(a+b) := by field_simp; linear_combination root
    dsimp only [gap]; split_ifs with le
    · have neg : x/a+x/b-1≤0 := by
        apply (mul_le_mul_iff_left₀ scale).mp; rw [den,zero_mul]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) sum.le
      rw [max_eq_left neg]; dsimp only [l]; field_simp; ring
    · have pos : 0≤x/a+x/b-1 := by
        apply (mul_le_mul_iff_left₀ scale).mp; rw [den,zero_mul]
        exact mul_nonneg (sub_pos.mpr (lt_of_not_ge le)).le sum.le
      rw [max_eq_right pos]; dsimp only [r]; field_simp; ring
  have left : gap h=s*h*(l-h)/(a*b) := by rw [piece,ite_eq_left le_rfl]
  have right : gap h=s*(a-h)*(h-r)/(a*b) := by
    rw [left]; dsimp only [l,r]; apply (div_left_inj₀ scale.ne').mpr
    linear_combination s*(z-1)*root
  have divsign (v : ℝ) : v/(a*b)<0 ↔ v<0 := by
    simpa only [zero_mul] using (div_lt_iff₀ scale : v/(a*b)<0 ↔ _)
  have mulsign (w v : ℝ) (pw : 0<w) : w*v<0 ↔ v<0 := by
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ pw : w*v<w*0 ↔ _)
  refine ⟨lh,hr,room,?_,?_,?_,?_,?_,?_⟩
  · intro x px; rw [piece]; split_ifs with le
    · rw [divsign,mulsign _ _ (mul_pos ps px.1),sub_neg]
      exact ⟨fun e => ⟨e,le.trans_lt hr⟩,fun e => e.1⟩
    · rw [divsign,mulsign _ _ (mul_pos ps (sub_pos.mpr px.2)),sub_neg]
      exact ⟨fun e => ⟨lh.trans (lt_of_not_ge le),e⟩,fun e => e.2⟩
  · intro x px; rcases lt_trichotomy x h with low|eq|high
    · have e : gap h<gap x := by
        rw [left,piece,ite_eq_left low.le,div_lt_div_iff_of_pos_right scale]
        have q : 0<h+x-l := by linarith only [lh,px.1]
        nlinarith only [mul_pos (mul_pos ps (sub_pos.mpr low)) q]
      simp [e.le,e.ne,low.ne]
    · simp [eq]
    · have e : gap h<gap x := by
        rw [right,piece,ite_eq_right high.not_ge,div_lt_div_iff_of_pos_right scale]
        have q : 0<a+r-h-x := by linarith only [px.2,hr]
        nlinarith only [mul_pos (mul_pos ps (sub_pos.mpr high)) q]
      simp [e.le,e.ne,high.ne']
  · dsimp only [h,l,r]; field_simp [sub_ne_zero.mpr order.ne']; ring
  · dsimp only [h,l,r]; field_simp [sub_ne_zero.mpr order.ne']; ring
  · exact (mul_div_cancel_left₀ _ pa.ne').symm
  · rw [left]; field_simp [(sub_pos.mpr lh).ne',ph.ne']; ring

end MathlibExt.Probability
