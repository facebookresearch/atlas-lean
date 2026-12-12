/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic

/-!
# One importance proposal for two possible totals

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite averages, p. 24; §2.3.3, sampling through components, pp. 29–30. Vadhan considers
finite averages and sampling a tagged union. The two-target robust proposal and its exact variance
certificate are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CommonProposalTwoTotals
open Finset Set
variable {I : Type*} [Fintype I]

/-- **Variance for one importance-weighted total.** Draw a site from the strictly
positive probability table $q$ and report its contribution divided by its sampling probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite averages, p. 24; §2.3.3, sampling through components, pp. 29–30. Vadhan studies
estimation from random samples. This finite importance variance is used here. -/
noncomputable def risk (a q : I → ℝ) := (∑ i,a i^2/q i)-(∑ i,a i)^2

/-- **One proposal minimizes the larger of two variances.** For two strictly positive contribution
tables on a finite nonempty alphabet, mix their squared entries and normalize the square roots.
Some fraction in the closed unit interval equalizes the resulting variances. Its proposal uniquely
minimizes the worst variance among all positive probability tables. For every competitor $p$ the
mixture-weighted variance increase equals $Z^2$ times the $p$-weighted sum of the squared relative
errors $(q_i-p_i)/p_i$, where $q$ is the optimal proposal and $Z$ the sum of the square roots; the
larger variance is at least this far above the optimum.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite averages, p. 24; §2.3.3, sampling through components, pp. 29–30. Vadhan estimates
finite averages and samples tagged components. The shared proposal for two totals, equalizer
existence and exact excess are proved here. -/
theorem design [Nonempty I] (a b : I → ℝ) (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i) :
    let U := Icc (0:ℝ) 1; let w := fun t i ↦ Real.sqrt (t*a i^2+(1-t)*b i^2)
    let Z := fun t ↦ ∑ i,w t i; let q := fun t i ↦ w t i/Z t
    let ok := fun p : I → ℝ ↦ (∀ i,0<p i) ∧ (∑ i,p i)=1
    ∃ t ∈ U,ok (q t) ∧ risk a (q t)=risk b (q t) ∧ ∀ p,ok p →
      let D := ∑ i,(w t i-Z t*p i)^2/p i
      t*risk a p+(1-t)*risk b p=risk a (q t)+D ∧
      risk a (q t)+D≤max (risk a p) (risk b p) ∧
        (max (risk a p) (risk b p)=risk a (q t) ↔ p=q t) := by
  intro U w Z q ok
  have wpos t (ht : t∈U) i : 0<w t i := by
    apply Real.sqrt_pos.mpr; by_cases e : t=0
    · simpa [e] using sq_pos_of_pos (pb i)
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm e)) (sq_pos_of_pos (pa i)))
        (mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _))
  have zpos t (ht : t∈U) : 0<Z t := sum_pos (fun i _ ↦ wpos t ht i) univ_nonempty
  have good t (ht : t∈U) : ok (q t) := ⟨fun i ↦ div_pos (wpos t ht i) (zpos t ht),by
    dsimp [q,Z]; rw [← sum_div,div_self (zpos t ht).ne']⟩
  have nn (v p : I → ℝ) (hp : ok p) : 0≤risk v p := by
    let m := ∑ i,v i
    have e i : (v i-m*p i)^2/p i=v i^2/p i-2*m*v i+m^2*p i := by field_simp [(hp.1 i).ne']; ring
    have h := sum_nonneg (s := univ) (fun i _ ↦ div_nonneg (sq_nonneg (v i-m*p i)) (hp.1 i).le)
    simp_rw [e,sum_add_distrib,sum_sub_distrib,← mul_sum,hp.2,mul_one] at h
    change 0≤(∑ i,v i^2/p i)-m^2; change 0≤_ - 2*m*m+m^2 at h; linarith only [h]
  have endpoint (v : I → ℝ) (pos : ∀ i,0<v i) : risk v (fun i ↦ v i/(∑ j,v j))=0 := by
    have S := sum_pos (s := univ) (fun i _ ↦ pos i) univ_nonempty
    have eq i : v i^2/(v i/(∑ j,v j))=(∑ j,v j)*v i := by field_simp [(pos i).ne']
    dsimp [risk]; simp_rw [eq,← mul_sum]; ring
  let g := fun t ↦ risk a (q t)-risk b (q t)
  have zero : 0∈U := ⟨le_rfl,zero_le_one⟩; have one : 1∈U := ⟨zero_le_one,le_rfl⟩
  have ends0 : q 0=fun i ↦ b i/(∑ j,b j) := by funext i; simp [q,Z,w,Real.sqrt_sq,(pb _).le]
  have ends1 : q 1=fun i ↦ a i/(∑ j,a j) := by funext i; simp [q,Z,w,Real.sqrt_sq,(pa _).le]
  have wc i : ContinuousOn (fun t ↦ w t i) U := by dsimp [w]; fun_prop
  have zc : ContinuousOn Z U := continuousOn_finsetSum _ (fun i _ ↦ wc i)
  have qc i : ContinuousOn (fun t ↦ q t i) U := (wc i).div zc (fun t ht ↦ (zpos t ht).ne')
  have rc v : ContinuousOn (fun t ↦ risk v (q t)) U :=
    (continuousOn_finsetSum _ (fun i _ ↦ continuousOn_const.div (qc i)
      (fun t ht ↦ ((good t ht).1 i).ne'))).sub continuousOn_const
  obtain ⟨t,ht,root⟩ := intermediate_value_Icc' zero_le_one ((rc a).sub (rc b))
    (show (0:ℝ)∈Icc (g 1) (g 0) by
    constructor
    · change risk a (q 1)-risk b (q 1)≤0
      rw [show risk a (q 1)=0 by rw [ends1,endpoint a pa]]
      linarith only [nn b (q 1) (good 1 one)]
    · change 0≤risk a (q 0)-risk b (q 0)
      rw [show risk b (q 0)=0 by rw [ends0,endpoint b pb]]
      linarith only [nn a (q 0) (good 0 zero)])
  have equal : risk a (q t)=risk b (q t) := sub_eq_zero.mp root
  refine ⟨t,ht,good t ht,equal,?_⟩; intro p hp D
  let mix := fun r : I → ℝ ↦ t*risk a r+(1-t)*risk b r
  have wm i : (w t i)^2=t*a i^2+(1-t)*b i^2 := Real.sq_sqrt (by
    exact add_nonneg (mul_nonneg ht.1 (sq_nonneg _))
      (mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _)))
  have mixture r : mix r=(∑ i,(w t i)^2/r i)-(t*(∑ i,a i)^2+(1-t)*(∑ i,b i)^2) := by
    dsimp [mix,risk]; simp_rw [wm,add_div,mul_div_assoc,sum_add_distrib,← mul_sum]; ring
  have cell i : (w t i-Z t*p i)^2/p i=(w t i)^2/p i-2*Z t*w t i+(Z t)^2*p i := by
    field_simp [(hp.1 i).ne']; ring
  have dsum : D=(∑ i,(w t i)^2/p i)-(Z t)^2 := by
    dsimp only [D]; simp_rw [cell,sum_add_distrib,sum_sub_distrib,← mul_sum,hp.2,mul_one]
    dsimp [Z]; ring
  have qcst i : (w t i)^2/q t i=Z t*w t i := by dsimp [q]; field_simp [(wpos t ht i).ne']
  have optimal : mix (q t)=risk a (q t) := by dsimp [mix]; rw [← equal]; ring
  have id : mix p=risk a (q t)+D := by
    rw [← optimal,mixture,mixture,dsum]; simp_rw [qcst,← mul_sum]; dsimp [Z]; ring
  have le : mix p≤max (risk a p) (risk b p) := by
    dsimp [mix]; rcases le_total (risk a p) (risk b p) with l|l
    · rw [max_eq_right l]; nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr l)]
    · rw [max_eq_left l]; nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr l)]
  refine ⟨id,id ▸ le,?_⟩; constructor
  · intro eq; have dn : D≤0 := by linarith only [eq,le,id]
    funext i
    have non (j : I) (_ : j∈(univ : Finset I)) := div_nonneg (sq_nonneg (w t j-Z t*p j)) (hp.1 j).le
    have h := (single_le_sum (s := univ) non (mem_univ i)).trans dn
    have v := (div_le_iff₀ (hp.1 i)).mp h
    have e : w t i-Z t*p i=0 := by nlinarith [sq_nonneg (w t i-Z t*p i)]
    apply (eq_div_iff (zpos t ht).ne').mpr; linarith only [e]
  · rintro rfl; simp [equal]

end MathlibExt.Probability.CommonProposalTwoTotals
