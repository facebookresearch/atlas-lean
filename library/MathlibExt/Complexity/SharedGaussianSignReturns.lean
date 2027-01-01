/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.SheppardArcsine
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Finset ProbabilityTheory MeasureTheory Distributions.SheppardArcsine
open scoped BigOperators

/-- **Sharing Gaussian variance has nondecreasing returns for positive-sign agreement, strict when
both the added weight and the increase in existing weight are positive.** Two jointly Gaussian
scores with standard normal marginals share a selected set of variance components, and their
correlation equals its total weight; for example, all shared components and both private residuals
are mutually independent centred Gaussians, with residual variances one minus the shared weight.
The weights are nonnegative and sum to less than one, so there is always private residual
variance. For the probability that both scores are positive, the marginal gain from sharing one
more component does not decrease with the weight already shared. It increases strictly exactly
when both the new weight and the increase in previously shared weight are positive. Among subsets
of a prescribed size the maximizing sets are exactly those with no heavier omitted component.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Sheppard’s Formula, p. 120, states the bivariate Gaussian quadrant
probability. The sharp finite allocation and strict increasing-returns criterion are proved
here. -/
theorem shared_gaussian_sign_returns {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ)
    (nw : ∀ i, 0 ≤ w i) (budget : (∑ i, w i) < 1) :
    let ρ := fun S : Finset I => ∑ i∈S,w i
    let G := fun S => (multivariateGaussian 0 (Matrix.of (fun i j : Fin 2 => if i=j then 1 else ρ
      S))).real
      {x | 0<x 0 ∧ 0<x 1}
    (∀ A B : Finset I,A⊆B → ∀ j∉B, G (insert j A)-G A≤G (insert j B)-G B ∧
      (G (insert j A)-G A<G (insert j B)-G B ↔ 0<w j ∧ ρ A<ρ B)) ∧
      ∀ A : Finset I, (∀ B : Finset I,B.card=A.card → G B≤G A) ↔ ∀ i∈A,∀ j∉A,w j≤w i := by
  classical
  intro ρ G
  have bound S : ρ S∈Set.Ico (0:ℝ) 1 := ⟨sum_nonneg (fun i _ => nw i),
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => nw i)).trans_lt budget⟩
  have form S : G S=1/4+arcsin (ρ S)/(2*π) := sheppard_quadrant_probability_arcsine _
    ⟨by linarith only [(bound S).1],(bound S).2⟩
  have compare A B : G A≤G B ↔ ρ A≤ρ B := by
    rw [form,form,add_le_add_iff_left,div_le_div_iff_of_pos_right (mul_pos two_pos pi_pos)]
    exact strictMonoOn_arcsin.le_iff_le ⟨by linarith only [(bound A).1],(bound A).2.le⟩
      ⟨by linarith only [(bound B).1],(bound B).2.le⟩
  have diff (h : ℝ) (ph : 0<h) : StrictMonoOn (fun x => arcsin (h+x)-arcsin x) (Set.Ico 0 (1-h)) :=
    by
    apply strictMonoOn_of_deriv_pos (convex_Ico ..)
    · exact (continuous_arcsin.comp (continuous_const.add continuous_id) |>.sub
        continuous_arcsin).continuousOn
    · intro x hx; rw [interior_Ico] at hx; have l : -1<h+x := by linarith only [hx.1,ph]
      have u : h+x<1 := by linarith only [hx.2]
      have p : -1<x := by linarith only [hx.1]
      have q : x<1 := by linarith only [hx.2,ph]
      have der := ((hasDerivAt_arcsin l.ne' u.ne).comp x ((hasDerivAt_id x).const_add h)).fun_sub
        (hasDerivAt_arcsin p.ne' q.ne)
      dsimp only [Function.comp_apply,id_eq] at der; rw [der.deriv]; simp only [mul_one]
      have hp : 0<h+x+1 := by linarith only [hx.1,ph]
      have dpos : 0<1-(h+x)^2 := by nlinarith only [mul_pos (sub_pos.mpr u) hp]
      apply sub_pos.mpr; apply one_div_lt_one_div_of_lt (sqrt_pos.mpr dpos)
      apply sqrt_lt_sqrt dpos.le
      nlinarith only [mul_pos ph (show 0<h+2*x by linarith only [hx.1,ph])]
  constructor
  · intro A B ab j notB; have notA : j∉A := fun h => notB (ab h)
    have t := sum_le_sum_of_subset_of_nonneg ab (fun i _ _ => nw i)
    have rA : ρ (insert j A)=w j+ρ A := sum_insert notA
    have rB : ρ (insert j B)=w j+ρ B := sum_insert notB
    simp only [form,rA,rB]; by_cases h : 0<w j
    · have mem B' (v : w j+ρ B'<1) : ρ B'∈Set.Ico 0 (1-w j) := ⟨(bound _).1,by linarith⟩
      have x := mem A (rA ▸ (bound (insert j A)).2); have y := mem B (rB ▸ (bound (insert j B)).2)
      have inc := diff _ h; have weak := inc.monotoneOn x y t
      have strong := inc.lt_iff_lt x y
      have normal (s : ℝ) : 1/4+arcsin (w j+s)/(2*π)-(1/4+arcsin s/(2*π))=
          (arcsin (w j+s)-arcsin s)/(2*π) := by ring
      rw [normal,normal,div_le_div_iff_of_pos_right (mul_pos two_pos pi_pos),
        div_lt_div_iff_of_pos_right (mul_pos two_pos pi_pos),and_iff_right h]
      exact ⟨weak,strong⟩
    · have z := le_antisymm (le_of_not_gt h) (nw j); simp [z]
  · intro A; simp_rw [compare]; constructor
    · intro best i hi j hj; let B := insert j (A.erase i)
      have m : j∉A.erase i := fun h => hj (mem_of_mem_erase h)
      have c : B.card=A.card := by rw [card_insert_of_notMem m,card_erase_add_one hi]
      have e := best B c; change w j≤_ ; change (∑ t∈insert j (A.erase i),w t)≤∑ t∈A,w t at e
      rw [sum_insert m] at e; linarith only [e,sum_erase_add A w hi]
    · intro ord B eq; have size : (B\A).card=(A\B).card := by
        have x := card_sdiff_add_card_inter B A; have y := card_sdiff_add_card_inter A B
        rw [inter_comm] at x; omega
      have equiv := Fintype.equivOfCardEq (show Fintype.card ↥(B\A)=Fintype.card ↥(A\B) by simpa
        only [Fintype.card_coe] using size)
      have le : (∑ i : ↥(B\A), w i.val)≤∑ i : ↥(A\B),w i.val := by
        rw [←Equiv.sum_comp equiv]; apply sum_le_sum; intro i _
        exact ord _ (mem_sdiff.mp (equiv i).property).1 _ (mem_sdiff.mp i.property).2
      dsimp only [ρ]; simp only [sum_coe_sort] at le
      have u := sum_sdiff (f := w) (inter_subset_right : A∩B ⊆ B)
      have v := sum_sdiff (f := w) (inter_subset_left : A∩B ⊆ A)
      simp at u v; linarith

end MathlibExt.Probability
