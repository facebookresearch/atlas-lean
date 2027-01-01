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
open Set Finset
open scoped BigOperators

/-- **Five-vote majority can erase a sharp individual advantage while three votes stay favorable.**
Conditional on a latent mean sign, votes are iid. Among finite priors making the
five-vote mean nonpositive, the largest possible one-vote mean is strictly positive.
A tangent point in $(-1/2,-1/3)$ determines it. The extremal prior uses precisely
that bias and one; the three-vote mean there is still positive. No prior with larger
individual advantage can reverse or tie the five-vote decision.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.1, p. 43, defines majority on odd panels. The extremal bias
reversal for a heterogeneous five-vote panel is proved here. -/
theorem five_vote_reversal_threshold :
    let h := fun x : ℝ => (15*x-10*x^3+3*x^5)/8
    let three := fun x : ℝ => (3*x-x^3)/2
    ∃ c ∈ Ioo (-1/2:ℝ) (-1/3),12*c^3+9*c^2-14*c-7=0 ∧
      let d := 15/8*(1-c^2)^2; let M := 1-1/d; let w := 1/(d*(1-c))
      0<M ∧ w∈Ioo (0:ℝ) 1 ∧ w*c+(1-w)=M ∧ w*h c+(1-w)=0 ∧ 0<w*three c+(1-w) ∧
        ∀ (I : Type) [Fintype I] (p x : I → ℝ),(∀ i,0≤p i ∧ x i∈Icc (-1:ℝ) 1) →
          (∑ i,p i)=1 → (∑ i,p i*h (x i))≤0 → (∑ i,p i*x i)≤M ∧
            ((∑ i,p i*x i)=M → ∀ i,0<p i → x i=c ∨ x i=1) := by
  intro h three; let K := fun c : ℝ => 12*c^3+9*c^2-14*c-7
  obtain ⟨c,ci,zero⟩ := intermediate_value_Icc' (by norm_num : (-1/2:ℝ)≤ -1/3)
    (show ContinuousOn K _ by dsimp only [K]; fun_prop)
    (show 0∈Icc (K (-1/3)) (K (-1/2)) by norm_num [K])
  have oc : c∈Ioo (-1/2:ℝ) (-1/3) :=
    ⟨lt_of_le_of_ne ci.1 (by rintro rfl; norm_num [K] at zero),
      lt_of_le_of_ne ci.2 (by rintro rfl; norm_num [K] at zero)⟩
  refine ⟨c,oc,zero,?_⟩; intro d M w
  have small : c^2<1/4 := by
    nlinarith only [mul_pos (show 0<c+1/2 by linarith only [oc.1])
      (show 0<1/2-c by linarith only [oc.2])]
  have big : 1<d := by dsimp only [d]; nlinarith only [small,sq_nonneg (c^2-1/4)]
  have pd := zero_lt_one.trans big; have dist : 1<1-c := by linarith only [oc.2]
  have den := mul_pos pd (zero_lt_one.trans dist)
  have hw : w∈Ioo (0:ℝ) 1 := ⟨div_pos zero_lt_one den,
    (div_lt_one den).mpr (one_lt_mul_of_lt_of_le big dist.le)⟩
  let line := fun x : ℝ => 1+d*(x-1)
  let Q := fun x : ℝ => -3*x^2-(3+6*c)*x+7-6*c-9*c^2
  have remn x : h x-line x=(x-c)^2*(1-x)*Q x/8 := by
    dsimp only [K] at zero; dsimp only [h,line,Q,d]; linear_combination ((x-1)*(x-2*c+1)/8)*zero
  have qpos x (hx : x∈Icc (-1:ℝ) 1) : 0<Q x := by
    dsimp only [Q]; nlinarith only [small,oc.1,oc.2,
      mul_nonneg (sub_nonneg.mpr hx.2) (show 0≤1+x by linarith only [hx.1]),
      mul_nonneg (show 0≤3+6*c by linarith only [oc.1]) (sub_nonneg.mpr hx.2)]
  have lo x (hx : x∈Icc (-1:ℝ) 1) : 0≤h x-line x := by
    rw [remn]; have := qpos x hx; have := sub_nonneg.mpr hx.2; positivity
  have contact : h c=line c := sub_eq_zero.mp (by rw [remn]; ring)
  have wm : w*c+(1-w)=M := by
    dsimp [w,M]; field_simp [(sub_pos.mpr (by linarith only [oc.2] : c<1)).ne']; ring
  have hm : w*h c+(1-w)=0 := by
    rw [contact]; dsimp [line,w]
    field_simp [(sub_pos.mpr (by linarith only [oc.2] : c<1)).ne']; ring
  have diff : h c<three c  := by
    dsimp only [three,h]; nlinarith only [mul_neg_of_neg_of_pos (show c<0 by linarith only [oc.2])
      (sq_pos_of_pos (show 0<1-c^2 by linarith only [small]))]
  refine ⟨sub_pos.mpr ((div_lt_one pd).mpr big),hw,wm,hm,
    by linarith only [hm,mul_lt_mul_of_pos_left diff hw.1],?_⟩
  intro I _ p x nn unit avg; let E := fun f : ℝ → ℝ => ∑ i,p i*f (x i)
  have delta : ∑ i,p i*(h (x i)-line (x i))=E h-(1+d*((∑ i,p i*x i)-1)) := by
    have id i : p i*(h (x i)-line (x i))=p i*h (x i)-p i-d*(p i*x i)+d*p i := by dsimp [line]; ring
    simp_rw [id]; rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,unit]
    dsimp only [E]; ring
  have nsum := sum_nonneg (s := univ) fun i _ => mul_nonneg (nn i).1 (lo _ (nn i).2)
  rw [delta] at nsum; change E h≤0 at avg
  have mline : d*M=d-1 := by dsimp [M]; field_simp
  refine ⟨(mul_le_mul_iff_right₀ pd).mp (by linarith only [nsum,avg,mline]),?_⟩
  intro eq i pi
  have single := single_le_sum (s := univ) (fun j _ =>
    mul_nonneg (nn j).1 (lo _ (nn j).2)) (mem_univ i)
  rw [delta,eq] at single
  have z : h (x i)-line (x i)=0 := le_antisymm
    (nonpos_of_mul_nonpos_right (by linarith only [single,mline,avg]) pi) (lo _ (nn i).2)
  rw [remn] at z
  have zeroProduct : (x i-c)^2*(1-x i)*Q (x i)=0 := by linarith only [z]
  rcases mul_eq_zero.mp ((mul_eq_zero.mp zeroProduct).resolve_right (qpos _ (nn i).2).ne') with y|y
  · exact Or.inl (sub_eq_zero.mp (sq_eq_zero_iff.mp y))
  · exact Or.inr (sub_eq_zero.mp y).symm

end MathlibExt.Probability
