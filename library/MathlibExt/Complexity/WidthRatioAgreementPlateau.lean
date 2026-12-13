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

/-- **A tolerance sweep has a blind width-ratio plateau with quadratic departure.**
Conditional on the two positive widths, draw independent uniform magnitudes on
$[0,\text{width}]$ for each. The widths are equal or have ratio $s>1$, the latter with unknown
probability $a\in(0,1]$. A tolerance accepts when the larger magnitude is at most its factor
times the smaller. For factors $1<l<h$, scale each agreement deficit from the equal-width case
by twice its factor. Compare the scaled deficit at $h$ divided by that at $l$. As $s$ grows this
ratio is constant through $l$ then strictly increases. Just above the plateau its departure is
quadratic. Above the plateau the two deficits fix the width ratio and unlike-width frequency; on
it they constrain only a single product.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, specifies independent draws from a finite
alphabet with positive masses. The continuous width-ratio survey and its tolerance plateau are
proved here. -/
theorem width_ratio_agreement_plateau (l h : ℝ) (pl : 1 < l) (lh : l < h) :
    let G := fun k s : ℝ => (if s≤k then (s-1)^2 else (k-1)*(2*s-k-1))/s
    let R := fun s => G h s/G l s
    (∀ s∈Ioc (1:ℝ) l,R s=1) ∧ StrictMonoOn R (Ici l) ∧
      (∀ s∈Icc l h,R s-1=(s-l)^2/((l-1)*(2*s-l-1))) ∧
        (∀ s a : ℝ,1<s → 0<a → a≤1 → ∀ t b : ℝ,1<t → 0<b → b≤1 →
          ((b*G l t=a*G l s ∧ b*G h t=a*G h s) ↔
            (s≤l ∧ t≤l ∧ b*((t-1)^2/t)=a*((s-1)^2/s)) ∨ (l<s ∧ t=s ∧ b=a))) := by
  intro G R; have l0 := zero_lt_one.trans pl; have ph := pl.trans lh
  have gpos k s (pk : 1<k) (ps : 1<s) : 0<G k s := by
    dsimp only [G]; split_ifs with e
    · exact div_pos (sq_pos_of_pos (sub_pos.mpr ps)) (zero_lt_one.trans ps)
    · exact div_pos (mul_pos (sub_pos.mpr pk) (by linarith only [lt_of_not_ge e,pk]))
        (zero_lt_one.trans ps)
  have flat s (ps : 1<s) (hs : s≤l) : R s=1 := by
    dsimp only [R,G]; rw [ite_eq_left hs,ite_eq_left (hs.trans lh.le)]
    exact div_self (div_pos (sq_pos_of_pos (sub_pos.mpr ps)) (zero_lt_one.trans ps)).ne'
  have mid s (s0 : l≤s) (s1 : s≤h) : R s-1=(s-l)^2/((l-1)*(2*s-l-1)) := by
    have low : (if s≤l then (s-1)^2 else (l-1)*(2*s-l-1))=(l-1)*(2*s-l-1) := by
      split_ifs with q; · have eq := le_antisymm q s0; rw [eq]; ring
      rfl
    have pos : 0<2*s-l-1 := by linarith only [pl,s0]
    have pp := mul_pos (sub_pos.mpr pl) pos
    dsimp only [R,G]; rw [ite_eq_left s1,low,div_div_div_cancel_right₀ (l0.trans_le s0).ne']
    apply (eq_div_iff pp.ne').mpr; rw [sub_mul,div_mul_cancel₀ _ pp.ne']; ring
  have high s (hs : h≤s) : R s=(h-1)*(2*s-h-1)/((l-1)*(2*s-l-1)) := by
    have low : (if s≤h then (s-1)^2 else (h-1)*(2*s-h-1))=(h-1)*(2*s-h-1) := by
      split_ifs with q; · have eq := le_antisymm q hs; rw [eq]; ring
      rfl
    dsimp only [R,G]
    rw [low,ite_eq_right (not_le.mpr (lh.trans_le hs)),div_div_div_cancel_right₀ (l0.trans_le
      (lh.le.trans hs)).ne']
  have midMono : StrictMonoOn R (Icc l h) := by
    intro a ha b hb ab; have l1 := sub_pos.mpr pl; have A := sub_nonneg.mpr ha.1
    have B := sub_pos.mpr (ha.1.trans_lt ab)
    have pos s (le : l≤s) : 0<(l-1)*(2*s-l-1) := mul_pos l1 (by linarith only [le,pl])
    have cmp : (a-l)^2/((l-1)*(2*a-l-1))<(b-l)^2/((l-1)*(2*b-l-1)) := by
      apply (div_lt_div_iff₀ (pos _ ha.1) (pos _ hb.1)).mpr
      have t := add_pos_of_pos_of_nonneg (mul_pos l1 (add_pos_of_nonneg_of_pos A B)) (mul_nonneg
        (by positivity : 0≤2*(a-l)) B.le)
      nlinarith only [mul_pos (mul_pos l1 (sub_pos.mpr ab)) t]
    linarith only [cmp,mid a ha.1 ha.2,mid b hb.1 hb.2]
  have hiMono : StrictMonoOn R (Ici h) := by
    intro a ha b hb ab; rw [high _ ha,high _ hb]
    have pos s (le : h≤s) : 0<(l-1)*(2*s-l-1) := mul_pos (sub_pos.mpr pl) (by linarith only [le,
      lh,pl])
    apply (div_lt_div_iff₀ (pos _ ha) (pos _ hb)).mpr
    nlinarith only [mul_pos (mul_pos (mul_pos (sub_pos.mpr ph) (sub_pos.mpr pl))
      (sub_pos.mpr ab)) (sub_pos.mpr lh)]
  have mono : StrictMonoOn R (Ici l) := by
    intro a ha b hb ab; by_cases left : h≤a
    · exact hiMono left (left.trans ab.le) ab
    · by_cases right : b≤h
      · exact midMono ⟨ha,(le_of_not_ge left)⟩ ⟨hb,right⟩ ab
      · exact (midMono ⟨ha,(le_of_not_ge left)⟩ ⟨lh.le,le_rfl⟩ (lt_of_not_ge left)).trans
          (hiMono le_rfl (le_of_not_ge right) (lt_of_not_ge right))
  refine ⟨fun s v => flat _ v.1 v.2,mono,fun s v => mid _ v.1 v.2,?_⟩
  intro s a ps pa _ t b pt pb _; constructor
  · rintro ⟨e,f⟩; have ratios : R t=R s := by
      apply (div_eq_div_iff (gpos _ _ pl pt).ne' (gpos _ _ pl ps).ne').mpr
      apply mul_left_cancel₀ pb.ne'; linear_combination G l s*f-G h s*e
    by_cases small : s≤l
    · have tl : t≤l := by
        by_contra! gt; have q := mono (show l∈Ici l from le_rfl) gt.le gt
        rw [flat l pl le_rfl,ratios,flat s ps small] at q; exact q.false
      left; exact ⟨small,tl,by simpa [G,tl,small] using e⟩
    · have ts : l<t := by
        by_contra! low
        have q := mono (show l∈Ici l from le_rfl) (le_of_not_ge small) (lt_of_not_ge small)
        rw [flat _ pl le_rfl,←ratios,flat _ pt low] at q; exact q.false
      have same := mono.injOn ts.le (le_of_not_ge small) ratios; subst t
      exact Or.inr ⟨lt_of_not_ge small,rfl,mul_right_cancel₀ (gpos _ _ pl ps).ne' e⟩
  · rintro (⟨s0,t0,eq⟩|⟨_,rfl,rfl⟩)
    · simpa [G,s0,t0,s0.trans lh.le,t0.trans lh.le] using And.intro eq eq
    · exact ⟨rfl,rfl⟩

end MathlibExt.Probability
