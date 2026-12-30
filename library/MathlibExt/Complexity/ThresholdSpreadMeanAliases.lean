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
open Set Finset
open scoped BigOperators

/-- **Adjacent between-bin spread gains have at most two positive mass fits.**
On an injective grid of at least four sites, record how the cross-cut distance changes when
the cut passes a site. If its mass is $p_i$, the marginal gain is $p_i\sum_jp_j(x_j-x_i)$:
rightward distances enter while leftward distances disappear. Suppose the mean lies strictly
between two adjacent sites, with other sites on both sides. The only other possible mean is
the unique zero of $\sum_i p_i/(t-x_i)$ in that gap. Each candidate forces all masses and is
attained; the two fits coincide precisely when that sum vanishes at the original mean.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, sets up a positive probability distribution on a
finite space. The two possible positive-mass fits to a complete between-bin absolute-spread
profile is proved here. -/
theorem threshold_spread_mean_aliases (n : ℕ)
    (p x : Fin (n + 4) → ℝ) (pp : ∀ i, 0 < p i) (law : ∑ i, p i = 1) (inj : Function.Injective x)
    (i j : Fin (n + 4)) (outer : x 0 < x i ∧ x j < x 3) (gap : ∀ a, x a ≤ x i ∨ x j ≤ x a)
    (left : x i < ∑ a, p a * x a) (right : (∑ a, p a * x a) < x j) :
    let m := ∑ a,p a*x a; let D := fun (q : Fin (n+4) → ℝ) i => q i*(∑ j,q j*(x j-x i))
    let R := fun t : ℝ => ∑ a,p a/(t-x a); let Q := fun t a => p a*(m-x a)/(t-x a)
    ∃ r∈Set.Ioo (x i) (x j),R r=0 ∧ (r=m ↔ R m=0) ∧
      (r≠m → (Q r 0-p 0)*(Q r 3-p 3)<0) ∧
      ((∀ a,0<Q r a) ∧ (∑ a,Q r a)=1 ∧ ∑ a,Q r a*x a=r) ∧
      ∀ q : Fin (n+4) → ℝ,(∀ a,0<q a) ∧ (∑ a,q a)=1 ∧ D q=D p ↔ q=p ∨ q=Q r := by
  classical
  intro m D R Q
  let l := x i; let h := x j; have lh : l<h := left.trans right
  have nz t (ht : t∈Ioo l h) a : t-x a≠0 := by
    rcases gap a with a|a <;> intro e <;>
      first | linarith only [ht.1,a,e] | linarith only [ht.2,a,e]
  have mono : StrictAntiOn R (Ioo l h) := by
    intro s hs t ht lt; apply sum_lt_sum_of_nonempty ⟨i,mem_univ _⟩; intro a _
    rcases gap a with L|H
    · exact div_lt_div_of_pos_left (pp a) (sub_pos.mpr (L.trans_lt hs.1)) (sub_lt_sub_right lt _)
    · have neg : 0<(s-x a)*(t-x a) := mul_pos_of_neg_of_neg (sub_neg.mpr (hs.2.trans_le H))
          (sub_neg.mpr (ht.2.trans_le H))
      apply sub_pos.mp; rw [div_sub_div _ _ (nz s hs a) (nz t ht a)]
      exact div_pos (by nlinarith only [mul_pos (pp a) (sub_pos.mpr lt)]) neg
  let w := fun (t : ℝ) a => if a=i then h-t else if a=j then -(t-l) else (t-l)*(h-t)/(t-x a)
  let f := fun t => ∑ a,p a*w t a
  have ij : i≠j := fun e => lh.ne (congrArg x e)
  have reg a (ai : a≠i) (aj : a≠j) t (ht : t∈Icc l h) : t-x a≠0 := by
    rcases gap a with L|H
    · exact (sub_pos.mpr ((lt_of_le_of_ne L (fun e => ai (inj e))).trans_le ht.1)).ne'
    · exact (sub_neg.mpr (ht.2.trans_lt (lt_of_le_of_ne H (fun e => aj (inj e.symm))))).ne
  have cont : ContinuousOn f (Icc l h) := by
    apply continuousOn_finsetSum; intro a _; dsimp only [w]
    by_cases ai : a=i; · simp only [ai,ite_true]; fun_prop
    by_cases aj : a=j; · subst a; simp only [ij.symm,ite_false,ite_true]; fun_prop
    simp only [ai,aj,ite_false]; fun_prop (disch := exact reg a ai aj)
  have L : f l>0 := by
    have v a : p a*w l a=if a=i then p i*(h-l) else 0 := by by_cases e : a=i <;> simp [w,e]
    dsimp only [f]; simp_rw [v]; simp only [sum_ite_eq', Finset.mem_univ, ite_true, gt_iff_lt]
    exact mul_pos (pp i) (sub_pos.mpr lh)
  have H : f h<0 := by
    have v a : p a*w h a=if a=j then -(p j*(h-l)) else 0 := by
      by_cases e : a=j; · subst a; simp [w,ij.symm]; ring
      by_cases g : a=i <;> simp [w,e,g,ij]
    dsimp only [f]; simp_rw [v]
    simp only [sum_ite_eq', Finset.mem_univ, ite_true, Left.neg_neg_iff]
    exact mul_pos (pp j) (sub_pos.mpr lh)
  obtain ⟨r,hr,zero⟩ := intermediate_value_Icc' lh.le cont ⟨H.le,L.le⟩
  have rr : r∈Ioo l h := ⟨lt_of_le_of_ne hr.1 (by rintro rfl; exact L.ne' zero),
    lt_of_le_of_ne hr.2 (by rintro rfl; exact H.ne zero)⟩
  have wz a : w r a=(r-l)*(h-r)/(r-x a) := by
    by_cases e : a=i
    · subst a; simp only [w,ite_true]; change _=(r-l)*(h-r)/(r-l)
      field_simp [(sub_pos.mpr rr.1).ne']
    by_cases g : a=j
    · subst a; simp only [w,e,ite_false,ite_true]; change _=(r-l)*(h-r)/(r-h)
      field_simp [(sub_ne_zero.mpr rr.2.ne)]; ring
    simp [w,e,g]
  have zr : R r=0 := by
    have e : (r-l)*(h-r)*R r=f r := by
      dsimp only [R,f]; rw [mul_sum]; apply sum_congr rfl
      intro a _; rw [wz]; ring
    exact (mul_eq_zero.mp (e.trans zero)).resolve_left
      (mul_pos (sub_pos.mpr rr.1) (sub_pos.mpr rr.2)).ne'
  have mulq t (ht : t∈Ioo l h) a : Q t a*(t-x a)=p a*(m-x a) := div_mul_cancel₀ _ (nz _ ht _)
  have sumq t (ht : t∈Ioo l h) : (∑ a,Q t a)=1+(m-t)*R t := by
    have pt a : Q t a=p a+(m-t)*(p a/(t-x a)) := by dsimp only [Q]; field_simp [nz _ ht _]; ring
    simp_rw [pt]; rw [sum_add_distrib,law,←mul_sum]
  have sumR : (∑ a,Q r a)=1 := by rw [sumq r rr,zr]; ring
  have muR : (∑ a,Q r a*x a)=r := by
    have e := sum_congr (s₁ := univ) rfl (fun a _ => mulq r rr a)
    simp only [mul_sub,sum_sub_distrib,←sum_mul,sumR,law,one_mul] at e; linarith only [e]
  have dq (q : Fin (n+4) → ℝ) (sq : ∑ a,q a=1) a : D q a=q a*((∑ i,q i*x i)-x a) := by
    dsimp only [D]; simp_rw [mul_sub]; rw [sum_sub_distrib,←sum_mul,sq,one_mul]; ring
  refine ⟨r,rr,zr,⟨fun e => e ▸ zr,fun h => mono.injOn rr ⟨left,right⟩ (zr.trans h.symm)⟩,
    ?_,⟨?_,sumR,muR⟩,?_⟩
  · intro ne
    have pt a : Q r a-p a=(m-r)*(p a/(r-x a)) := by
      dsimp only [Q]; field_simp [nz _ rr _]; ring
    rw [pt,pt,show (m-r)*(p 0/(r-x 0))*((m-r)*(p 3/(r-x 3)))=
      (m-r)^2*((p 0/(r-x 0))*(p 3/(r-x 3))) by ring]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr ne.symm))
      (mul_neg_of_pos_of_neg (div_pos (pp _) (sub_pos.mpr (outer.1.trans rr.1)))
        (div_neg_of_pos_of_neg (pp _) (sub_neg.mpr (rr.2.trans outer.2))))
  · intro a; rcases gap a with L|H
    · exact div_pos (mul_pos (pp a) (sub_pos.mpr (L.trans_lt left)))
          (sub_pos.mpr (L.trans_lt rr.1))
    · exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (pp a) (sub_neg.mpr (right.trans_le H)))
          (sub_neg.mpr (rr.2.trans_le H))
  · intro q; constructor
    · rintro ⟨pq,sq,hq⟩; let t := ∑ i,q i*x i
      have eq a : q a*(t-x a)=p a*(m-x a) := by rw [←dq q sq,←dq p law,hq]
      have tl : l<t := by
        by_contra! b; have v := eq i
        nlinarith only [v,mul_nonpos_of_nonneg_of_nonpos (pq i).le (sub_nonpos.mpr b),
          mul_pos (pp i) (sub_pos.mpr left)]
      have th : t<h := by
        by_contra! b; have v := eq j
        nlinarith only [v,mul_nonneg (pq j).le (sub_nonneg.mpr b),
          mul_neg_of_pos_of_neg (pp j) (sub_neg.mpr right)]
      have ts : t∈Ioo l h := ⟨tl,th⟩
      have forced : q=Q t := funext fun a => (eq_div_iff (nz t ts a)).mpr (eq a)
      have zero : (m-t)*R t=0 := by have v := sumq t ts; rw [←forced,sq] at v; linarith only [v]
      rcases mul_eq_zero.mp zero with a|a
      · left; funext a; apply mul_right_cancel₀ (nz t ts a); have z := eq a
        rwa [sub_eq_zero.mp ‹m-t=0›] at z
      · exact Or.inr ((mono.injOn ts rr (a.trans zr.symm)) ▸ forced)
    · rintro (rfl|e); · exact ⟨pp,law,rfl⟩
      subst q; refine ⟨?_,sumR,funext fun a => ?_⟩
      · intro a; rcases gap a with L|H
        · exact div_pos (mul_pos (pp a) (sub_pos.mpr (L.trans_lt left)))
            (sub_pos.mpr (L.trans_lt rr.1))
        · exact div_pos_of_neg_of_neg
            (mul_neg_of_pos_of_neg (pp a) (sub_neg.mpr (right.trans_le H)))
            (sub_neg.mpr (rr.2.trans_le H))
      · rw [dq _ sumR,dq _ law,muR]; exact mulq r rr a

end MathlibExt.Probability
