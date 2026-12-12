/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Sharp mean range under bounded response weights

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite oracle sampling and averages, p. 24. Vadhan asks for an average from sampled oracle
scores. The nonuniform response model and the threshold characterization for the corrected mean
are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.BoundedResponseMeanRange
open Finset
variable {I : Type*} [Fintype I]

/-- **Response-adjusted mean.** Multiply each observed label mass by an inverse
response weight and normalize. Multiplying all adjusted masses by the same positive factor has no
effect.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite oracle sampling and averages, p. 24. Vadhan estimates means of oracle values. This
functional adjusts a respondent profile before taking its mean. -/
noncomputable def mean (q f w : I → ℝ) := (∑ i,q i*w i*f i)/(∑ i,q i*w i)

/-- **Sharp bounds from interval response weights.** Let observed masses be
nonnegative with positive total. Each unknown correction weight lies between given
positive bounds. There are attainable endpoint means. To attain the upper endpoint,
positive-mass labels strictly above it must use the upper weight and those below it the
lower weight. The lower endpoint has the reverse rule. Labels exactly at the endpoint
or of zero mass impose no extra restriction. Both endpoints can be attained at corners
of the weight box, without any assumption that scores are distinct.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite oracle sampling and averages, p. 24. Vadhan studies finite oracle averages. The
bounded response correction and all extremal-weight conditions are proved here. -/
theorem extrema (q f l h : I → ℝ) (qn : ∀ i, 0 ≤ q i) (mass : 0 < ∑ i, q i)
    (lp : ∀ i, 0 < l i) (box : ∀ i, l i ≤ h i) :
    let ok := fun (w : I → ℝ) ↦ ∀ i,l i≤w i ∧ w i≤h i
    let corner := fun (w : I → ℝ) ↦ ∀ i,w i=l i ∨ w i=h i
    ∃ L H : I → ℝ,ok L ∧ ok H ∧ corner L ∧ corner H ∧ ∀ w,ok w →
      let a := mean q f L; let b := mean q f H
      a≤mean q f w ∧ mean q f w≤b ∧
      (mean q f w=b ↔ ∀ i,0<q i → (b<f i → w i=h i) ∧ (f i<b → w i=l i)) ∧
      (mean q f w=a ↔ ∀ i,0<q i → (f i<a → w i=h i) ∧ (a<f i → w i=l i)) := by
  classical
  intro ok corner
  have somePos : ∃ i,0<q i := by by_contra! no; linarith [sum_nonpos (s := univ) (fun i _ ↦ no i)]
  have denom w (vw : ok w) : 0<∑ i,q i*w i := by
    obtain ⟨i,hp⟩ := somePos
    exact sum_pos' (fun j _ ↦ mul_nonneg (qn _) ((lp j).trans_le (vw j).1).le)
      ⟨i,mem_univ _,mul_pos hp ((lp _).trans_le (vw _).1)⟩
  let W := fun (c : I → Bool) i ↦ if c i then h i else l i
  have inBox c : ok (W c) := by intro i; dsimp [W]; split_ifs <;> simp [box]
  have atEnd c : corner (W c) := by intro i; dsimp [W]; split_ifs <;> simp
  have center (g w : I → ℝ) z : (∑ i,q i*w i*(g i-z))=(∑ i,q i*w i*g i)-z*(∑ i,q i*w i) := by
    simp_rw [mul_sub,sum_sub_distrib,← sum_mul]; ring
  have maximize (g : I → ℝ) : ∃ H, ok H ∧ corner H ∧ ∀ w,ok w →
      mean q g w≤mean q g H ∧ (mean q g w=mean q g H ↔ ∀ i,0<q i →
        (mean q g H<g i → w i=h i) ∧ (g i<mean q g H → w i=l i)) := by
    obtain ⟨c,_,largest⟩ := exists_max_image univ (fun c ↦ mean q g (W c)) univ_nonempty
    let b := mean q g (W c); let a := fun i ↦ decide (b<g i)
    let F := fun (w : I → ℝ) i ↦ q i*w i*(g i-b)
    have sign w (v : ok w) : ((∑ i,F w i)≤0 ↔ mean q g w≤b) ∧ ((∑ i,F w i)=0 ↔ mean q g w=b) := by
      dsimp only [F,mean]
      rw [center,div_le_iff₀ (denom _ v),div_eq_iff (denom _ v).ne']
      constructor <;> constructor <;> intro z <;> linarith
    have term w (vw : ok w) i : F w i≤F (W a) i := by
      dsimp [F,W,a]; split_ifs with z
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (vw i).2 (qn i))
          (sub_nonneg.mpr (le_of_lt (by simpa using z)))
      · exact mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left (vw i).1 (qn i))
          (sub_nonpos.mpr (by simpa using z))
    have za : (∑ i,F (W a) i)=0 := by
      have le := (sign _ (inBox a)).1.mpr (largest _ (mem_univ a))
      have ge := sum_le_sum (s := univ) (fun i _ ↦ term _ (inBox c) i)
      have z := (sign _ (inBox c)).2.mpr rfl; linarith
    refine ⟨W c,inBox c,atEnd c,?_⟩; intro w vw
    refine ⟨(sign _ vw).1.mp (by linarith [sum_le_sum (s := univ) (fun i _ ↦ term w vw i)]),?_⟩
    constructor
    · intro eq i pos; have z : (∑ j,(F (W a) j-F w j))=0 := by
        rw [sum_sub_distrib,za,(sign _ vw).2.mpr eq,sub_self]
      have ge j := sub_nonneg.mpr (term w vw j)
      have same := sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun j _ ↦ ge j)).mp z i
        (mem_univ _))
      dsimp only [F] at same; constructor <;> intro strict
      · change b<g i at strict; have s : 0<g i-b := sub_pos.mpr strict
        have : W a i=h i := by simp [W,a,strict]
        rw [this] at same; exact (mul_left_cancel₀ pos.ne' (mul_right_cancel₀ s.ne' same)).symm
      · change g i<b at strict; have s : g i-b<0 := sub_neg.mpr strict
        have : W a i=l i := by simp [W,a,not_lt.mpr strict.le]
        rw [this] at same; exact (mul_left_cancel₀ pos.ne' (mul_right_cancel₀ s.ne same)).symm
    · intro condition; apply (sign _ vw).2.mp; rw [← za]; apply sum_congr rfl; intro i _
      by_cases z : q i=0; · simp [F,z]
      have hh := condition i (lt_of_le_of_ne (qn i) (Ne.symm z))
      rcases lt_trichotomy b (g i) with lo|eq|hi <;> dsimp only [F]
      · rw [hh.1 lo]; simp [W,a,lo]
      · rw [eq,sub_self]; simp
      · rw [hh.2 hi]; simp [W,a,not_lt.mpr hi.le]
  obtain ⟨H,vh,ch,upper⟩ := maximize f; obtain ⟨L,vl,cl,lower⟩ := maximize (fun i ↦ -f i)
  have neg w : mean q (fun i ↦ -f i) w= -mean q f w := by simp [mean,Finset.sum_neg_distrib,neg_div]
  refine ⟨L,H,vl,vh,cl,ch,?_⟩; intro w vw a b
  have up := upper w vw; have low := lower w vw; simp_rw [neg] at low
  exact ⟨by linarith [low.1],up.1,up.2,by simpa only [neg_inj,neg_lt_neg_iff] using low.2⟩

end MathlibExt.Probability.BoundedResponseMeanRange
