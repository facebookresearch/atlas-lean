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
open Real Set Finset
open scoped BigOperators

/-- **A missing silent bin in a three-sensor count has two different collision endpoints.**
Take independent bits with success probabilities strictly between zero and one, retaining
precisely nonempty panels, those with at least one success. Divide the retained one- and
two-success bins by the three-success bin. These give the pair sum and sum of three failure
odds. Write these as $3(m^2-h^2)$ and $3m$. In the interior regime $m>2h>0$, all three
underlying bit probabilities can stay strictly interior throughout the whole silence
interval. Its lower endpoint forces the two *larger* odds to coincide and its upper
endpoint the two *smaller* odds. Every intermediate silence ratio has exactly one sorted
rate triple. At either end the discrepancy of the middle odds from their limiting value has
square-root scale; the bound below states the lower end, and the upper end follows by
reflection. One disjoint-repeat audit restores silence: compare two retained independent
panels and ask if their success sets are disjoint. Use independent copies with the same
biases; recovery requires $v=\mathbb E[2^{\mathrm{count}}\mid\text{retained}]>2$, in
particular at least two bits under these hypotheses.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent binary coordinates. The
missing-silence calibration for three count sensors is proved here. -/
theorem zero_suppressed_three_bit_band (m h : ℝ) (ph : 0 < h) (room : 2 * h < m) :
    let f := fun t : ℝ => m^3-3*m*h^2+h^3*(t^3-3*t)
    let fit := fun a b c z : ℝ => 0<a ∧ a≤b ∧ b≤c ∧ a+b+c=3*m ∧ a*b+a*c+b*c=3*(m^2-h^2) ∧ a*b*c=z
    (∀ {I : Type*} [Fintype I] (p : I → ℝ),(∀ i,p i∈Set.Ioo (0:ℝ) 1) →
      let z := ∏ i,(1-p i); let v := ((∏ i,(1+p i))-z)/(1-z)
      let d := ((∏ i,(1-(p i)^2))-2*z+z^2)/(1-z)^2
      v>2 → z=d/(v-2+d)) ∧
    (∀ z,(∃ a b c,fit a b c z) ↔ z∈Set.Icc (f 1) (f (-1))) ∧
      ∀ a b c z,fit a b c z → (z=f 1 ↔ b=c) ∧ (z=f (-1) ↔ a=b) ∧
        (z-f 1)/(3*h)≤(b-(m+h))^2 ∧ (b-(m+h))^2≤(z-f 1)/h ∧
          ∀ A B C,fit A B C z → a=A ∧ b=B ∧ c=C := by
  intro f fit
  have dec : StrictAntiOn f (Icc (-1:ℝ) 1) := by
    intro x hx y hy xy; have small : x*y<1 := by
      by_cases px : 0≤x
      · have a : x*y≤x := mul_le_of_le_one_right px hy.2; linarith only [a,xy,hy.2]
      · have a : 0≤x*(x-y) := mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge px)
          (sub_nonpos.mpr xy.le)
        have strict := mul_pos_of_neg_of_neg (lt_of_not_ge px) (sub_neg.mpr xy)
        have b := mul_nonneg (sub_nonneg.mpr hx.2) (show 0≤1+x by linarith only [hx.1])
        nlinarith only [strict,b]
    have sx := mul_nonneg (sub_nonneg.mpr hx.2) (show 0≤1+x by linarith only [hx.1])
    have sy := mul_nonneg (sub_nonneg.mpr hy.2) (show 0≤1+y by linarith only [hy.1])
    have hi : 0<3-(x^2+x*y+y^2) := by nlinarith only [sx,sy,small]
    dsimp only [f]; nlinarith only [mul_pos (mul_pos (pow_pos ph 3) (sub_pos.mpr xy)) hi]
  have middle a b c z (ok : fit a b c z) :
      let t := (b-m)/h; t∈Set.Icc (-1:ℝ) 1 ∧ z=f t ∧ (t=1 ↔ b=c) ∧ (t= -1 ↔ a=b) := by
    obtain ⟨_,ab,bc,sum,pair,prod⟩ := ok; intro t
    have rel : (b-a)*(c-b)=3*(h^2-(b-m)^2) := by linear_combination 2*b*sum-pair
    have sign := mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr bc)
    have mag : |b-m|≤h := (sq_le_sq₀ (abs_nonneg _) ph.le).mp (by rw [sq_abs]; nlinarith only
      [rel,sign])
    have bounds := abs_le.mp mag
    have bl : t∈Set.Icc (-1:ℝ) 1 := ⟨(le_div_iff₀ ph).mpr (by linarith only [bounds.1]),
      (div_le_iff₀ ph).mpr (by linarith only [bounds.2])⟩
    have formula : z=f t := by dsimp only [f,t]; field_simp; linear_combination -prod+b*pair-b^2*sum
    have tie : (a=b ∨ b=c) ↔ b-m=h ∨ b-m= -h := by
      constructor
      · rintro (rfl|rfl) <;> apply sq_eq_sq_iff_eq_or_eq_neg.mp <;> nlinarith only [rel]
      · intro e; have zero : (b-a)*(c-b)=0 := by
          rcases e with e|e <;> rw [e] at rel <;> nlinarith only [rel]
        rcases mul_eq_zero.mp zero with v|v
        · exact Or.inl (sub_eq_zero.mp v).symm
        · exact Or.inr (sub_eq_zero.mp v).symm
    have eh : t=1 ↔ b-m=h := by dsimp only [t]; rw [div_eq_iff ph.ne',one_mul]
    have el : t= -1 ↔ b-m= -h := by dsimp only [t]; rw [div_eq_iff ph.ne',neg_one_mul]
    rw [eh,el]; refine ⟨bl,formula,?_,?_⟩
    · constructor
      · intro e; rcases tie.mpr (Or.inl e) with a|a
        · exfalso; linarith only [a,sum,bc,e,ph]
        · exact a
      · intro eq; rcases tie.mp (Or.inr eq) with e|e
        · exact e
        · exfalso; linarith only [eq,sum,ab,e,ph]
    · constructor
      · intro e; rcases tie.mpr (Or.inr e) with a|a
        · exact a
        · exfalso; linarith only [a,sum,ab,e,ph]
      · intro eq; rcases tie.mp (Or.inl eq) with e|e
        · exfalso; linarith only [eq,sum,bc,e,ph]
        · exact e
  have make t (ht : t∈Set.Icc (-1:ℝ) 1) : ∃ a b c,fit a b c (f t) := by
    let d := sqrt (12-3*t^2)
    have sq := mul_nonneg (sub_nonneg.mpr ht.2) (show 0≤1+t by linarith only [ht.1])
    have dp : 0≤d := sqrt_nonneg _; have dd : d^2=12-3*t^2 := sq_sqrt (by nlinarith only [sq])
    have lo : 3*|t|≤d := (sq_le_sq₀ (by positivity) dp).mp (by nlinarith only [sq,dd,sq_abs t])
    have cap : t+d≤4 := by
      by_contra! ne; have a : 0<d-(4-t) := by linarith only [ne]
      nlinarith only [mul_pos a (show 0<d+(4-t) by linarith only [ht.2,dp]),dd,sq_nonneg (t-1)]
    let a := m+h*(-t-d)/2; let b := m+h*t; let c := m+h*(-t+d)/2
    refine ⟨a,b,c,?_,?_,?_,?_,?_,?_⟩ <;> dsimp only [a,b,c,f]
    · nlinarith only [room,mul_le_mul_of_nonneg_left cap ph.le]
    · nlinarith only [mul_nonneg ph.le (show 0≤d+3*t by linarith only [lo,neg_le_abs t])]
    · nlinarith only [mul_nonneg ph.le (show 0≤d-3*t by linarith only [lo,le_abs_self t])]
    · ring
    · linear_combination -h^2*dd/4
    · linear_combination -(m+h*t)*h^2*dd/4
  have L : (-1:ℝ)∈Set.Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have R : (1:ℝ)∈Set.Icc (-1:ℝ) 1 := by constructor <;> norm_num
  refine ⟨?_,?_⟩
  · intro I _ p box z v d hi
    have pair : (∏ i,(1-(p i)^2))=z*(∏ i,(1+p i)) := by
      dsimp only [z]; rw [←prod_mul_distrib]; apply prod_congr rfl; intro i _; ring
    have non : z≠1 := by
      intro e; dsimp only [v] at hi; rw [e,sub_self,div_zero] at hi; norm_num at hi
    have q := sub_ne_zero.mpr (Ne.symm non); have den : v-2≠0 := sub_ne_zero.mpr hi.ne'
    have identity : d*(1-z)=z*(v-2) := by dsimp only [d,v]; rw [pair]; field_simp [q]; ring
    have live : v-2+d≠0 := by
      intro eq; apply den; nlinarith only [identity,eq,congrArg (fun x : ℝ => z*x) eq]
    apply (eq_div_iff live).mpr; linear_combination -identity
  constructor
  · intro z; constructor
    · rintro ⟨a,b,c,ok⟩; obtain ⟨bl,rfl,_,_⟩ := middle _ _ _ _ ok
      exact ⟨dec.antitoneOn bl R bl.2,dec.antitoneOn L bl bl.1⟩
    · intro hz
      obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc' (by norm_num : (-1:ℝ)≤1) (f := f)
        (by dsimp only [f]; fun_prop) hz
      exact make t ht
  · intro a b c z ok; obtain ⟨bl,eq,high,low⟩ := middle _ _ _ _ ok
    have e := dec.injOn; refine ⟨?_,?_,?_,?_,?_⟩
    · rw [eq]; exact (⟨fun h => e bl R h,fun h => by rw [h]⟩ : f _=f 1 ↔ _).trans high
    · rw [eq]; exact (⟨fun h => e bl L h,fun h => by rw [h]⟩ : f _=f (-1) ↔ _).trans low
    · apply (div_le_iff₀ (by positivity)).mpr; let t := (b-m)/h
      have id : z-f 1=h*(b-m-h)^2*(t+2) := by rw [eq]; dsimp only [f,t]; field_simp; ring
      nlinarith only [id,mul_nonneg (mul_nonneg ph.le (sq_nonneg (b-m-h))) (sub_nonneg.mpr bl.2)]
    · apply (le_div_iff₀ ph).mpr; let t := (b-m)/h
      have id : z-f 1=h*(b-m-h)^2*(t+2) := by rw [eq]; dsimp only [f,t]; field_simp; ring
      nlinarith only [id,mul_nonneg (mul_nonneg ph.le (sq_nonneg (b-m-h)))
        (show 0≤t+1 by linarith only [bl.1])]
    · intro A B C other; obtain ⟨bb,E,_,_⟩ := middle _ _ _ _ other
      have mId := (div_left_inj₀ ph.ne').mp (e bl bb (eq.symm.trans E)); have bEq : b=B := by
        linarith only [mId]
      subst B; obtain ⟨_,l,r,u,v,k⟩ := ok; obtain ⟨_,L,R,U,V,K⟩ := other
      have sum : a+c=A+C := by linarith only [u,U]
      have mul : a*c=A*C := by linear_combination v-V-b*sum
      have roots : (a-A)*(a-C)=0 := by linear_combination a*sum-mul
      rcases mul_eq_zero.mp roots with z|z <;>
        exact ⟨by linarith only [z,sum,l,r,L,R],rfl,by linarith only [z,sum,l,r,L,R]⟩

end MathlibExt.Probability
