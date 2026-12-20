/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real
open scoped BigOperators

/-- **When two positive alphabet laws share a standardized contrast.**
A contrast is a real score of mean zero and second moment one. Two positive laws on the
same finite alphabet of at least two letters have one common contrast exactly when some
letter has unchanged mass, or at least two letters gain and at least two lose mass.
Whenever a common contrast exists, one can take it constant outside at most four letters.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.7, p. 209, specifies an orthonormal basis containing the
constant function. Existence of a single nonconstant score that is centered and standardized
under two different alphabet laws, with a four-letter construction is proved here. -/
theorem shared_alphabet_contrast {I : Type*} [Fintype I] [Nontrivial I] (p q : I → ℝ)
    (hp : ∀ i, 0 < p i) (p1 : ∑ i, p i = 1) (q1 : ∑ i, q i = 1) :
    let ok := fun w f : I → ℝ => (∑ i, w i * f i) = 0 ∧ (∑ i, w i * f i ^ 2) = 1
    let two := fun w v : I → ℝ => ∃ i j, i ≠ j ∧ w i < v i ∧ w j < v j
    let condition := (∃ i, p i = q i) ∨ (two p q ∧ two q p)
    ((∃ f, ok p f ∧ ok q f) ↔ condition) ∧ (condition →
      ∃ (f : I → ℝ) (c : ℝ) (S : Finset I), ok p f ∧ ok q f ∧ S.card ≤ 4 ∧ ∀ i ∉ S, f i = c) := by
  classical
  intro ok two condition
  let d := fun i => p i - q i
  have moments (w f : I → ℝ) (c : ℝ) :
      (∑ i, w i * (f i - c)^2) = (∑ i, w i * f i^2) -
        2*c*(∑ i,w i*f i) + c^2*(∑ i,w i) := by
    simp_rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro i _; ring
  have norm (g : I → ℝ) (S : Finset I) (size : S.card ≤ 4) (supp : ∀ i ∉ S, g i = 0)
      (nc : ∃ i j, g i ≠ g j) (e1 : (∑ i,d i*g i)=0) (e2 : (∑ i,d i*g i^2)=0) :
      ∃ (f : I → ℝ) (c : ℝ) (T : Finset I), ok p f ∧ ok q f ∧ T.card≤4 ∧ ∀ i∉T,f i=c := by
    dsimp only [d] at e1 e2; simp_rw [sub_mul,sum_sub_distrib] at e1 e2
    let m := ∑ i,p i*g i; let v := ∑ i,p i*(g i-m)^2
    have mq : (∑ i,q i*g i)=m := (sub_eq_zero.mp e1).symm
    have vq : (∑ i,q i*(g i-m)^2)=v := by
      dsimp only [v]; rw [moments,moments,←sub_eq_zero.mp e2,p1,q1,mq]
    have zz i := mul_nonneg (hp i).le (sq_nonneg (g i-m))
    have pv : 0<v := lt_of_le_of_ne (sum_nonneg (fun i _ => zz i)) (by
      intro eq; obtain ⟨i,j,ne⟩ := nc
      have same l : g l=m := by
        have z := (sum_eq_zero_iff_of_nonneg (fun l _ => zz l)).mp eq.symm l (mem_univ l)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (hp l).ne'))
      exact ne ((same i).trans (same j).symm))
    let f := fun i => (g i-m)/sqrt v
    have good w (unit : (∑ i,w i)=1) (mean : (∑ i,w i*g i)=m) (var : (∑ i,w i*(g i-m)^2)=v) :
        ok w f := by
      dsimp only [ok,f]; constructor
      · simp_rw [←mul_div_assoc,←sum_div,mul_sub,sum_sub_distrib,←sum_mul,unit,one_mul,mean,
          sub_self,zero_div]
      · simp_rw [div_pow,←mul_div_assoc,←sum_div,sq_sqrt pv.le,var,div_self pv.ne']
    refine ⟨f,-m/sqrt v,S,good p p1 rfl rfl,good q q1 mq vq,size,fun i hi => ?_⟩
    dsimp only [f]; rw [supp i hi,zero_sub]
  have make (cond : condition) : ∃ (f : I → ℝ) (c : ℝ) (S : Finset I),
      ok p f ∧ ok q f ∧ S.card≤4 ∧ ∀ i∉S,f i=c := by
    rcases cond with ⟨a,eq⟩|⟨⟨k,l,kl,hk,hl⟩,⟨a,b,ab,ha,hb⟩⟩
    · let g := fun i => if i=a then (1:ℝ) else 0
      obtain ⟨j,nj⟩ := exists_ne a
      apply norm g {a} (by simp) (by intro i hi; simpa [g] using hi) ⟨a,j,by simp [g,nj]⟩
      · simp [d,g,mul_ite,eq]
      · simp [d,g,mul_ite,eq]
    · have da : 0<d a := sub_pos.mpr ha; have db : 0<d b := sub_pos.mpr hb
      have dk : d k<0 := sub_neg.mpr hk; have dl : d l<0 := sub_neg.mpr hl
      have ak : a≠k := by rintro rfl; linarith only [da,dk]
      have al : a≠l := by rintro rfl; linarith only [da,dl]
      have bk : b≠k := by rintro rfl; linarith only [db,dk]
      have bl : b≠l := by rintro rfl; linarith only [db,dl]
      let u := 1/d a+1/d b; let v := -(1/d k+1/d l); let t := sqrt (u/v)
      have pu : 0<u := add_pos (one_div_pos.mpr da) (one_div_pos.mpr db)
      have pv : 0<v := neg_pos.mpr (add_neg (one_div_neg.mpr dk) (one_div_neg.mpr dl))
      have ts : t^2*v=u := by
        dsimp only [t]; rw [sq_sqrt (div_pos pu pv).le,div_mul_cancel₀ _ pv.ne']
      let g := fun i => if i=a then 1/d a else if i=b then -(1/d b) else
        if i=k then t/d k else if i=l then -(t/d l) else 0
      have calcSum (F : ℝ → ℝ) (z : F 0=0) :
          (∑ i,d i*F (g i))=d a*F (1/d a)+d b*F (-(1/d b))+d k*F (t/d k)+d l*F (-(t/d l)) := by
        have cell i : d i*F (g i)=(if i=a then d a*F (1/d a) else 0)+
            (if i=b then d b*F (-(1/d b)) else 0)+(if i=k then d k*F (t/d k) else 0)+
            (if i=l then d l*F (-(t/d l)) else 0) := by
          by_cases x : i=a; · subst i; simp [g,ab,ak,al]
          by_cases y : i=b; · subst i; simp [g,x,bk,bl]
          by_cases w : i=k; · subst i; simp [g,x,y,kl]
          by_cases v : i=l; · subst i; simp [g,x,y,w]
          simp [g,x,y,w,v,z]
        simp_rw [cell,sum_add_distrib]; simp
      have small : ({a,b,k,l}:Finset I).card≤4 := by
        simp [Finset.card_insert_of_notMem,ab,ak,al,bk,bl,kl]
      have non : g a≠g b := by
        simp only [g,ite_true,ite_eq_right ab.symm]
        linarith only [one_div_pos.mpr da,one_div_pos.mpr db]
      apply norm g {a,b,k,l} small (by intro i hi; simp at hi; simp [g,hi]) ⟨a,b,non⟩
      case e1 =>
        exact (calcSum (fun x => x) rfl).trans (by
          field_simp [da.ne',db.ne',dk.ne,dl.ne]; ring)
      case e2 =>
        rw [calcSum (fun x => x^2) (by norm_num)]; dsimp only [u,v] at ts
        field_simp [da.ne',db.ne',dk.ne,dl.ne] at ts ⊢; linear_combination -ts
  refine ⟨⟨?_,fun h => by obtain ⟨f,_,_,a,b,_⟩ := make h; exact ⟨f,a,b⟩⟩,make⟩
  rintro ⟨f,hpF,hqF⟩; by_cases anyEq : ∃ i,p i=q i; · exact .inl anyEq
  have nc : ¬∀ i,f i=0 := by intro zero; have one := hpF.2; simp [zero] at one
  have side (s t : I → ℝ) (su : (∑ i,s i)=1) (tu : (∑ i,t i)=1) (sf : ok s f) (tf : ok t f)
      (ne : ∀ i,s i≠t i) : two s t := by
    have other a : ∃ j,j≠a ∧ s j<t j := by
      by_contra! h
      have pos i : 0≤(s i-t i)*(f i-f a)^2 := by
        by_cases eq : i=a; · simp [eq]
        exact mul_nonneg (sub_nonneg.mpr (h i eq)) (sq_nonneg _)
      have zero : (∑ i,(s i-t i)*(f i-f a)^2)=0 := by
        simp_rw [sub_mul,sum_sub_distrib,moments,sf.1,sf.2,tf.1,tf.2,su,tu,sub_self]
      have eq i : f i=f a := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp
        ((sum_eq_zero_iff_of_nonneg (fun i _ => pos i)).mp zero i (mem_univ i))).resolve_left
          (sub_ne_zero.mpr (ne i))))
      have c : (∑ i,s i*f i)=(∑ i,s i)*f a := by
        rw [sum_mul]; exact sum_congr rfl fun i _ => congrArg (fun v => s i*v) (eq i)
      rw [su,one_mul,sf.1] at c; exact nc (fun i => (eq i).trans c.symm)
    obtain ⟨a,_,ha⟩ := other (Classical.arbitrary I); obtain ⟨b,ba,hb⟩ := other a
    exact ⟨a,b,ba.symm,ha,hb⟩
  exact .inr ⟨side p q p1 q1 hpF hqF (fun i e => anyEq ⟨i,e⟩),
    side q p q1 p1 hqF hpF (fun i e => anyEq ⟨i,e.symm⟩)⟩

end MathlibExt.Probability
