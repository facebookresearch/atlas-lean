/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set Finset MeasureTheory Filter
open scoped BigOperators

/-- **The second-arrival winner law identifies all relative label rates.**
A finite nonempty family of independent Poisson clocks with positive rates competes to
accumulate two arrivals. Only
the winning label is reported. Conditional on label $i$'s standardized second-arrival
time $x$, another clock survives with probability $(1+x r_j/r_i)e^{-x r_j/r_i}$.
The winner probabilities are unchanged by a common rate scaling and by no other change.
In fact each label maximally increased in relative rate gains strictly in winning chance
whenever the two rate profiles are not proportional.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(b), pp. 37–38, asks about collisions between independent
samples of a cube density. Identification from the label reaching its second Poisson arrival
first is proved here. -/
theorem second_arrival_winner_inverse {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (p q : I → ℝ) (pp : ∀ i, 0 < p i) (pq : ∀ i, 0 < q i) :
    let S := fun x : ℝ => (1+x)*exp (-x)
    let W := fun (r : I → ℝ) i => ∫ x in Set.Ioi (0:ℝ),x*exp (-x)*
      ∏ j∈univ.erase i,S (x*(r j/r i))
    let proportional := ∃ c>0,∀ j,q j=c*p j
    (W p=W q ↔ proportional) ∧ (¬proportional → ∀ i,(∀ j,q j/p j≤q i/p i) → W p i<W q i) := by
  classical
  intro S W proportional
  let F := fun (r : I → ℝ) i (x : ℝ) => x*exp (-x)*∏ j∈univ.erase i,S (x*(r j/r i))
  have surv : StrictAntiOn S (Set.Ioi 0) := strictAntiOn_of_deriv_neg (convex_Ioi _) (by
    dsimp only [S]; fun_prop) (by
      intro x hx; have px : 0<x := interior_subset hx
      have d := (((hasDerivAt_id x).const_add 1).mul (hasDerivAt_id x).neg.exp).deriv
      change deriv (fun x : ℝ => (1+x)*exp (-x)) x<0
      convert (show -(x*exp (-x))<0 by exact neg_neg_of_pos (mul_pos px (exp_pos _))) using 1
      convert d using 1 <;> first | rfl | (dsimp only [id_eq,Pi.neg_apply]; ring))
  have ps x (px : 0<x) : 0<S x := mul_pos (by linarith) (exp_pos _)
  have le1 x : S x≤1 := by
    dsimp only [S]; rw [exp_neg,←div_eq_mul_inv,div_le_one (exp_pos x)]
    linarith only [add_one_le_exp x]
  have integ r (pos : ∀ i,0<r i) i : IntegrableOn (F r i) (Set.Ioi 0) := by
    have dom : IntegrableOn (fun x : ℝ => x*exp (-x)) (Set.Ioi 0) := by
      simpa only [rpow_one,neg_one_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow
        (p := 1) (s := 1) (b := 1) (by norm_num) one_pos one_pos
    apply dom.mono' (by apply Continuous.aestronglyMeasurable; dsimp only [F,S]; fun_prop)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    have px : 0<x := hx
    have a : 0≤∏ j∈univ.erase i,S (x*(r j/r i)) :=
      prod_nonneg (fun j _ => (ps _ (mul_pos px (div_pos (pos j) (pos i)))).le)
    have b := prod_le_one₀ (s := univ.erase i)
      (fun j _ => (ps _ (mul_pos px (div_pos (pos j) (pos i)))).le)
      (fun j _ => le1 (x*(r j/r i)))
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_pos px (exp_pos _)).le a)]
    exact mul_le_of_le_one_right (mul_pos px (exp_pos _)).le b
  have strictly (no : ¬proportional) i (top : ∀ j,q j/p j≤q i/p i) : W p i<W q i := by
    obtain ⟨k,small⟩ : ∃ j,q j/p j<q i/p i := by
      by_contra! h; apply no; refine ⟨q i/p i,div_pos (pq i) (pp i),fun j => ?_⟩
      exact (div_eq_iff (pp j).ne').mp (le_antisymm (top j) (h j))
    have kr : k≠i := by rintro rfl; exact lt_irrefl _ small
    have le j : q j/q i≤p j/p i := (div_le_div_iff₀ (pq i) (pp i)).mpr
      (by linarith only [(div_le_div_iff₀ (pp j) (pp i)).mp (top j)])
    have lt : q k/q i<p k/p i := (div_lt_div_iff₀ (pq i) (pp i)).mpr
      (by linarith only [(div_lt_div_iff₀ (pp k) (pp i)).mp small])
    have point x (px : 0<x) : F p i x<F q i x := by
      apply mul_lt_mul_of_pos_left _ (mul_pos px (exp_pos _))
      apply prod_lt_prod₀ (fun j _ => ps _ (mul_pos px (div_pos (pp j) (pp i))))
        (fun j _ => surv.antitoneOn (mul_pos px (div_pos (pq j) (pq i)))
          (mul_pos px (div_pos (pp j) (pp i))) (mul_le_mul_of_nonneg_left (le j) px.le))
      exact ⟨k,mem_erase.mpr ⟨kr,mem_univ _⟩,surv (mul_pos px (div_pos (pq k) (pq i)))
        (mul_pos px (div_pos (pp k) (pp i))) (mul_lt_mul_of_pos_left lt px)⟩
    let G := fun x => F q i x-F p i x
    have ig : IntegrableOn G (Set.Ioi 0) := (integ q pq i).sub (integ p pp i)
    have nn : 0≤ᵐ[volume.restrict (Set.Ioi 0)] G := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
      exact sub_nonneg.mpr (point x hx).le
    have inc : Set.Ioo (0:ℝ) 1⊆Function.support G ∩ Set.Ioi 0 := fun x hx =>
      ⟨(sub_pos.mpr (point x hx.1)).ne',hx.1⟩
    have positive : 0<∫ x in Set.Ioi 0,G x := (setIntegral_pos_iff_support_of_nonneg_ae nn ig).mpr
      ((show 0<volume (Set.Ioo (0:ℝ) 1) by simp [Real.volume_Ioo]).trans_le (measure_mono inc))
    change 0<∫ x in Set.Ioi 0,F q i x-F p i x at positive
    rw [integral_sub (integ q pq i) (integ p pp i)] at positive; exact sub_pos.mp positive
  refine ⟨⟨?_,?_⟩,strictly⟩
  · intro equal; by_contra no
    obtain ⟨i,_,top⟩ := exists_max_image univ (fun i => q i/p i) univ_nonempty
    exact (strictly no i (fun j => top j (mem_univ _))).ne (congrFun equal i)
  · rintro ⟨c,hc,eq⟩; funext i; have scale j : q j/q i=p j/p i := by rw [eq,eq]; field_simp
    dsimp only [W]; simp_rw [scale]

end MathlibExt.Probability
