/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianCdf
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open Set Metric MeasureTheory ProbabilityTheory

/-- **Two Gaussian tubes lose two midpoint density contributions when they meet.**
Place two points at $m-d,m+d$ on the standard Gaussian line, with $d>0$. Below contact,
the mass of their radius-$r$ neighborhood is the sum of the individual interval masses;
from $r=d$ onwards it is the mass of the outer span. At contact the right radial derivative
is the sum of the densities at $m-2d$ and $m+2d$. The left derivative is larger by exactly
twice the density at $m$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.15(a), p. 372, which asks about boundary and enlargement
limits at radius zero for six subsets of the line including one point. For two separated
centers, the finite-radius mass formulas and derivative jump at first contact under standard
Gaussian measure are proved here. -/
theorem gaussian_tube_contact_jump (m d : ℝ) (hd : 0 < d) :
    let μ := gaussianReal 0 1
    let F := fun t : ℝ => cdf μ t
    let φ := gaussianPDFReal 0 1
    let M := fun r => μ.real (ball (m-d) r ∪ ball (m+d) r)
    let span := fun r => F (m+d+r) - F (m-d-r)
    let inner := fun r => F (m+d-r) - F (m-d+r)
    let slope := φ (m+d+d) + φ (m-d-d)
    (∀ r ∈ Icc 0 d, M r = span r - inner r) ∧ (∀ r ∈ Ici d, M r = span r) ∧
      HasDerivWithinAt M (slope + 2 * φ m) (Icc 0 d) d ∧ HasDerivWithinAt M slope (Ici d) d := by
  intro μ F φ M span inner slope
  have : NullSingletonClass μ :=
    nullSingletonClass_gaussianReal (μ := (0:ℝ)) (by norm_num : (1:NNReal)≠0)
  have intv a b (h : a ≤ b) : μ.real (Ioc a b) = F b - F a := by
    have sets : Ioc a b = Iic b \ Iic a := by ext x; simp
    rw [sets,measureReal_sdiff (Iic_subset_Iic.mpr h) measurableSet_Iic]
    simp only [F,cdf_eq_real]
  have rep r : M r = μ.real (Ioc (m-d-r) (m-d+r) ∪ Ioc (m+d-r) (m+d+r)) := by
    dsimp only [M]; rw [Real.ball_eq_Ioo, Real.ball_eq_Ioo]
    exact measureReal_congr (Ioo_ae_eq_Ioc.union Ioo_ae_eq_Ioc)
  have left r (hr : r ∈ Icc 0 d) : M r = span r - inner r := by
    have dis : Disjoint (Ioc (m-d-r) (m-d+r)) (Ioc (m+d-r) (m+d+r)) := by
      refine Set.disjoint_left.mpr fun x ⟨_,hx⟩ ⟨hy,_⟩ => ?_; linarith only [hx,hy,hr.2]
    rw [rep,measureReal_union dis measurableSet_Ioc,intv _ _ (by linarith only [hr.1]),
      intv _ _ (by linarith only [hr.1])]; dsimp [span,inner]; ring
  have right r (hr : d ≤ r) : M r = span r := by
    rw [rep,Ioc_union_Ioc' (by linarith) (by linarith),min_eq_left (by linarith),
      max_eq_right (by linarith),intv _ _ (by linarith)]
  have plus a : HasDerivAt (fun r => F (a+r)) (φ (a+d)) d := by
    simpa only [mul_one,Function.comp_def,id_eq] using
      (hasDerivAt_stdNormal_cdf (a+d)).comp d ((hasDerivAt_id d).const_add a)
  have minus a : HasDerivAt (fun r => F (a-r)) (-φ (a-d)) d := by
    simpa only [mul_neg, mul_one,Function.comp_def,id_eq] using
      (hasDerivAt_stdNormal_cdf (a-d)).comp d ((hasDerivAt_id d).const_sub a)
  have ds : HasDerivAt span slope d := by
    simpa only [span,slope,Pi.sub_def,sub_neg_eq_add] using (plus (m+d)).sub (minus (m-d))
  have di : HasDerivAt inner (-φ m - φ m) d := by
    simpa only [inner,Pi.sub_def,add_sub_cancel_right,sub_add_cancel] using
      (minus (m+d)).sub (plus (m-d))
  refine ⟨left, right, ?_, ds.hasDerivWithinAt.congr_of_mem right le_rfl⟩
  rw [show slope + 2*φ m = slope - (-φ m - φ m) by ring]
  exact (ds.sub di).hasDerivWithinAt.congr_of_mem left ⟨hd.le,le_rfl⟩

end MathlibExt.Probability
