/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real
open scoped BigOperators

/-- **Tilted discordance odds recover the ordering of two distinct item slopes.**
Two conditionally independent binary responses have log odds $a+s u$ and $b+t u$
at latent ability $u$. A second population reweights the first by a positive strictly
increasing function of ability. Every baseline mass is positive, and at least two items have
distinct abilities.
For distinct slopes, the odds of a first-only rather than a second-only success are
strictly greater in the tilted population exactly when $s>t$; otherwise they strictly
fall. The conclusion allows arbitrary intercepts and arbitrary common positive
ability-dependent sampling weights, absorbed into the baseline masses.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, considers binary coordinates of unequal biases.
Recovery of the ordering of two distinct logistic item slopes by contrasting discordance odds
between ability populations is proved here. -/
theorem discordant_item_slope_order {I : Type*} [Fintype I] (p u : I → ℝ) (h : ℝ → ℝ)
    (pp : ∀ i, 0 < p i) (ph : ∀ i, 0 < h (u i)) (mono : StrictMono h) (i j : I)
    (distinct : u i < u j) (a b s t : ℝ) (diff : s ≠ t) :
    let A := fun k => exp (a+s*u k); let B := fun k => exp (b+t*u k)
    let n := fun k => A k/((1+A k)*(1+B k)); let d := fun k => B k/((1+A k)*(1+B k))
    let O := fun w : I → ℝ => (∑ k,w k*n k)/(∑ k,w k*d k)
    let shift := O (fun k => p k*h (u k))-O p
    (0<shift ↔ t<s) ∧ (shift<0 ↔ s<t) := by
  classical
  intro A B n d O shift; let w := fun k => p k*d k; let v := fun k => exp ((a-b)+(s-t)*u k)
  have pw k : 0<w k := by dsimp only [w,d,A,B]; exact mul_pos (pp k) (by positivity)
  have dd : 0<∑ k,w k := sum_pos (fun k _ => pw k) ⟨i,mem_univ i⟩
  have dh : 0<∑ k,w k*h (u k) := sum_pos (fun k _ => mul_pos (pw k) (ph k)) ⟨i,mem_univ i⟩
  have rel k : n k=d k*v k := by
    have eq : (a-b)+(s-t)*u k=(a+s*u k)-(b+t*u k) := by ring
    dsimp only [n,d,v,A,B]; rw [eq,exp_sub]; field_simp [(exp_pos _).ne']
  let Z := ∑ k,∑ l,w k*w l*(h (u k)-h (u l))*(v k-v l)
  have prod (f g : I → ℝ) : (∑ k,f k)*(∑ l,g l)=∑ k,∑ l,f k*g l := by
    rw [sum_mul]; simp_rw [mul_sum]
  have e : 2*((∑ k,w k*h (u k)*v k)*(∑ l,w l)-(∑ k,w k*v k)*(∑ l,w l*h (u l)))=Z := by
    let F := fun k l => (w k*h (u k)*v k)*(w l)-(w k*v k)*(w l*h (u l))
    have symm : (∑ k,∑ l,F l k)=∑ k,∑ l,F k l := sum_comm
    have term k l : w k*w l*(h (u k)-h (u l))*(v k-v l)=F k l+F l k := by dsimp only [F]; ring
    dsimp only [Z]; simp_rw [term,sum_add_distrib,symm,prod,←sum_sub_distrib]; dsimp only [F]; ring
  have compare : shift=Z/(2*(∑ k,w k)*(∑ k,w k*h (u k))) := by
    have left k : p k*h (u k)*d k=w k*h (u k) := by dsimp only [w]; ring
    have num k : p k*h (u k)*n k=w k*h (u k)*v k := by rw [rel]; dsimp only [w]; ring
    have base k : p k*n k=w k*v k := by rw [rel]; dsimp only [w]; ring
    dsimp only [shift,O]; simp_rw [num,base,left]; change _/(∑ k,w k*h (u k))-_/(∑ k,w k)=_
    rw [←e]; field_simp [dd.ne',dh.ne']
  have signed (f : I → ℝ) (inc : ∀ k l,u k<u l → f k<f l) (eq : ∀ k l,u k=u l → f k=f l) :
      0<∑ k,∑ l,w k*w l*(h (u k)-h (u l))*(f k-f l) := by
    let T := fun k l => w k*w l*(h (u k)-h (u l))*(f k-f l)
    have nz k l (lt : u k<u l) : 0<T k l := by
      dsimp only [T]; rw [mul_assoc]; exact mul_pos (mul_pos (pw k) (pw l))
        (mul_pos_of_neg_of_neg (sub_neg.mpr (mono lt)) (sub_neg.mpr (inc k l lt)))
    have nn k l : 0≤T k l := by
      rcases lt_trichotomy (u k) (u l) with h|h|h; · exact (nz k l h).le
      · dsimp only [T]; rw [eq k l h,sub_self,mul_zero]
      · have same : T k l=T l k := by dsimp only [T]; ring
        rw [same]; exact (nz l k h).le
    exact (nz i j distinct).trans_le ((single_le_sum (fun l _ => nn i l) (mem_univ j)).trans
      (single_le_sum (fun k _ => sum_nonneg (fun l _ => nn k l)) (mem_univ i)))
  have den : 0<2*(∑ k,w k)*(∑ k,w k*h (u k)) := by positivity
  rcases lt_or_gt_of_ne diff with lo|hi
  · have pos := signed (fun k => -v k) (fun k l kl => by
        apply neg_lt_neg; apply exp_lt_exp.mpr
        nlinarith only [mul_lt_mul_of_neg_left kl (sub_neg.mpr lo)])
      (fun k l kl => by dsimp only [v]; rw [kl])
    have neg : Z<0 := by
      have term k l : w k*w l*(h (u k)-h (u l))*(-v k- -v l)=
          -(w k*w l*(h (u k)-h (u l))*(v k-v l)) := by ring
      simp_rw [term,sum_neg_distrib] at pos; exact neg_pos.mp pos
    rw [compare]; exact ⟨iff_of_false (not_lt.mpr (div_neg_of_neg_of_pos neg den).le) lo.not_gt,
      iff_of_true (div_neg_of_neg_of_pos neg den) lo⟩
  · have pos := signed v (fun k l kl => by
        apply exp_lt_exp.mpr; nlinarith only [mul_lt_mul_of_pos_left kl (sub_pos.mpr hi)])
      (fun k l kl => by dsimp only [v]; rw [kl])
    rw [compare]
    exact ⟨iff_of_true (div_pos pos den) hi,iff_of_false (div_pos pos den).not_gt hi.not_gt⟩

end MathlibExt.Probability
