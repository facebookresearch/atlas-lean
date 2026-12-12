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

private theorem stratumMoment {n : ℕ} (w x : Fin n → ℝ) (a b : ℝ) (p : ∀ i, 0 ≤ w i)
    (sum : ∑ i, w i = 1) (box : ∀ i, x i ∈ Set.Icc a b) :
    (∑ i,w i*x i)∈Set.Icc a b ∧ ∑ i,w i*(x i)^2≤(a+b)*(∑ i,w i*x i)-a*b := by
  have low := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ =>
    mul_le_mul_of_nonneg_left (box i).1 (p i))
  have high := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ =>
    mul_le_mul_of_nonneg_left (box i).2 (p i))
  rw [←sum_mul,sum,one_mul] at low high
  refine ⟨⟨low,high⟩,?_⟩
  have point i : w i*(x i)^2≤(a+b)*(w i*x i)-w i*(a*b) := by
    have e := mul_nonneg (p i) (mul_nonneg (sub_nonneg.mpr (box i).1) (sub_nonneg.mpr (box i).2))
    linarith only [e]
  have z := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => point i)
  rwa [sum_sub_distrib,←mul_sum,←sum_mul,sum,one_mul] at z

/-- **The upper mean-square boundary recovers two hidden intervals and their mixture weight.**
Each stratum carries a finitely supported probability law, on $[a,b]$ and $[c,d]$ respectively,
with $a<b$, $c<d$ and $a+b<c+d$. The first weight satisfies $0<p<1$. The upper
boundary of pooled second moment at fixed pooled mean first moves that latter stratum
through its width, then the former. Both segments are attained by endpoint laws.
Their three vertices identify both supports and $p$, without separate stratum means.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Figure 11.1, p. 353, shows real test functions used to compare
distributions. Identification of two interval supports from an attainable mean and second-moment
frontier is proved here. -/
theorem two_stratum_frontier_inverse (p a b c d : ℝ) (pp : p ∈ Ioo (0 : ℝ) 1)
    (ab : a < b) (cd : c < d) (mid : a + b < c + d) :
    let vals := fun (p a c : ℝ) => (p*a+(1-p)*c,p*a^2+(1-p)*c^2)
    let V := fun p a b c d => (vals p a c,vals p a d,vals p b d)
    let l := p*a+(1-p)*c; let W := (1-p)*(d-c); let H := p*(b-a)
    let s := fun m => min W (m-l); let r := fun m => m-l-s m
    let line := fun m => (vals p a c).2+(c+d)*s m+(a+b)*r m
    (∀ m∈Set.Icc l (l+W+H),
      let u := a+r m/p; let v := c+s m/(1-p)
      u∈Set.Icc a b ∧ v∈Set.Icc c d ∧ p*u+(1-p)*v=m ∧
        p*((a+b)*u-a*b)+(1-p)*((c+d)*v-c*d)=line m ∧
        (∀ n k (w x : Fin n → ℝ) (q y : Fin k → ℝ),
          (∀ i,0≤w i) → (∑ i,w i)=1 → (∀ i,x i∈Set.Icc a b) →
          (∀ i,0≤q i) → (∑ i,q i)=1 → (∀ i,y i∈Set.Icc c d) →
          p*(∑ i,w i*x i)+(1-p)*(∑ i,q i*y i)=m →
          p*(∑ i,w i*(x i)^2)+(1-p)*(∑ i,q i*(y i)^2)≤line m) ∧
        ∃ g∈Set.Icc (0:ℝ) 1,∃ h∈Set.Icc (0:ℝ) 1,
          (1-g)*a+g*b=u ∧ (1-h)*c+h*d=v ∧
          p*((1-g)*a^2+g*b^2)+(1-p)*((1-h)*c^2+h*d^2)=line m) ∧
      ∀ P A B C D : ℝ,
        (V P A B C D=V p a b c d ↔ P=p ∧ A=a ∧ B=b ∧ C=c ∧ D=d) := by
  intro vals V l W H s r line
  have q := sub_pos.mpr pp.2; have pw : 0<W := mul_pos q (sub_pos.mpr cd)
  have ph : 0<H := mul_pos pp.1 (sub_pos.mpr ab)
  constructor
  · intro m h u v
    have ss : 0≤s m := le_min pw.le (sub_nonneg.mpr h.1)
    have sw : s m≤W := min_le_left _ _; have sl : s m≤m-l := min_le_right _ _
    have rr : 0≤r m := sub_nonneg.mpr sl
    have rh : r m≤H := by
      rcases le_total W (m-l) with z|z
      · dsimp only [r,s]; rw [min_eq_left z]; linarith only [h.2]
      · dsimp only [r,s]; rw [min_eq_right z]; linarith only [ph]
    have eu : p*(u-a)=r m := by dsimp only [u]; field_simp [pp.1.ne']; ring
    have ev : (1-p)*(v-c)=s m := by dsimp only [v]; field_simp [q.ne']; ring
    have split : m=l+s m+r m := by dsimp only [r]; ring
    have ua : u∈Set.Icc a b := by
      dsimp only [u]; constructor
      · linarith only [div_nonneg rr pp.1.le]
      · have h : r m≤(b-a)*p := by dsimp only [H] at rh; linarith only [rh]
        linarith only [(div_le_iff₀ pp.1).mpr h]
    have vc : v∈Set.Icc c d := by
      dsimp only [v]; constructor
      · linarith only [div_nonneg ss q.le]
      · have h : s m≤(d-c)*(1-p) := by dsimp only [W] at sw; linarith only [sw]
        linarith only [(div_le_iff₀ q).mpr h]
    have sec : p*((a+b)*u-a*b)+(1-p)*((c+d)*v-c*d)=line m := by
      dsimp only [line,vals]; linear_combination (a+b)*eu+(c+d)*ev
    refine ⟨ua,vc,?_,sec,?_,?_⟩
    · dsimp only [l] at split; linear_combination eu+ev-split
    · intro n k w x qx y pw swt hx pq sqt hy hm
      obtain ⟨hU,hA⟩ := stratumMoment w x a b pw swt hx
      obtain ⟨hZ,hB⟩ := stratumMoment qx y c d pq sqt hy
      let U := ∑ i,w i*x i; let Z := ∑ i,qx i*y i
      have z : (1-p)*(Z-c)≤s m := by
        apply le_min
        · exact mul_le_mul_of_nonneg_left (sub_le_sub_right hZ.2 _) q.le
        · dsimp only [l]; linarith only [hm,mul_nonneg pp.1.le (sub_nonneg.mpr hU.1)]
      have bound := mul_nonneg (sub_nonneg.mpr mid.le) (sub_nonneg.mpr z)
      dsimp only [line,vals,r,l,U,Z] at *
      nlinarith only [mul_le_mul_of_nonneg_left hA pp.1.le,mul_le_mul_of_nonneg_left hB q.le,
        bound,show (a+b)*(p*(∑ i,w i*x i)+(1-p)*(∑ i,qx i*y i))=(a+b)*m by rw [hm]]
    · let g := (u-a)/(b-a); let h := (v-c)/(d-c)
      have ga : g*(b-a)=u-a := div_mul_cancel₀ _ (sub_pos.mpr ab).ne'
      have hd : h*(d-c)=v-c := div_mul_cancel₀ _ (sub_pos.mpr cd).ne'
      refine ⟨g,⟨div_nonneg (sub_nonneg.mpr ua.1) (sub_pos.mpr ab).le,
        (div_le_one (sub_pos.mpr ab)).mpr (sub_le_sub_right ua.2 _)⟩,h,
        ⟨div_nonneg (sub_nonneg.mpr vc.1) (sub_pos.mpr cd).le,
        (div_le_one (sub_pos.mpr cd)).mpr (sub_le_sub_right vc.2 _)⟩,?_,?_,?_⟩
      · linear_combination ga
      · linear_combination hd
      · linear_combination sec+p*(b+a)*ga+(1-p)*(d+c)*hd
  · intro P A B C D; constructor
    · intro eq; dsimp only [V,vals] at eq; simp only [Prod.mk.injEq] at eq
      obtain ⟨⟨l,h⟩,⟨k,i⟩,v,j⟩ := eq
      have w : (1-P)*(D-C)=(1-p)*(d-c) := by linear_combination k-l
      have g : P*(B-A)=p*(b-a) := by linear_combination v-k
      have dc : C+D=c+d := by
        apply mul_right_cancel₀ pw.ne'; change (C+D)*((1-p)*(d-c))=(c+d)*((1-p)*(d-c))
        linear_combination i-h-(C+D)*w
      have ba : A+B=a+b := by
        apply mul_right_cancel₀ ph.ne'; change (A+B)*(p*(b-a))=(a+b)*(p*(b-a))
        linear_combination j-i-(A+B)*g
      have weights : (P-p)*(a+b-(c+d))=0 := by
        linear_combination l+v-P*ba-(1-P)*dc
      have eqp := sub_eq_zero.mp ((mul_eq_zero.mp weights).resolve_right (sub_ne_zero.mpr mid.ne))
      subst P; have widths := mul_left_cancel₀ pp.1.ne' g; have Width := mul_left_cancel₀ q.ne' w
      exact ⟨rfl,by linarith only [widths,ba],by linarith only [widths,ba],
        by linarith only [Width,dc],by linarith only [Width,dc]⟩
    · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩; rfl

end MathlibExt.Probability
