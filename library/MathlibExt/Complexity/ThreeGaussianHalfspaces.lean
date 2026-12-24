/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.StdGaussianHyperplane
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open MeasureTheory ProbabilityTheory Set Real
open MathlibExt.Probability.Distributions.StdGaussianHyperplane

/-- **Three Gaussian signs have an orthant probability determined by their pairwise angles.**
For a standard Gaussian vector in a finite-dimensional real inner product space and unit
directions $u,v,w$, the probability of three strictly positive projections is $1/8$ plus
$[\arcsin\langle u,v\rangle+\arcsin\langle u,w\rangle+\arcsin\langle v,w\rangle]/(4\pi)$.
The directions may coincide or be linearly dependent.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Example 11.19 and equation (11.1), p. 332, evaluate a two-coordinate
Gaussian quadrant probability. The three-halfspace identity for arbitrary unit directions in a
finite-dimensional real inner product space, including linearly dependent triples, is proved
here. -/
theorem three_gaussian_halfspaces {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (u v w : E)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (stdGaussian E).real {x | 0 < inner ℝ u x ∧ 0 < inner ℝ v x ∧ 0 < inner ℝ w x} =
      1/8+(arcsin (inner ℝ u v)+arcsin (inner ℝ u w)+arcsin (inner ℝ v w))/(4*π) := by
  classical
  let μ := stdGaussian E
  let A := fun a : E => {x : E | 0 < inner ℝ a x}
  let T := (A u ∩ A v) ∩ A w
  let N := ((A u ∪ A v) ∪ A w)ᶜ
  have am a : MeasurableSet (A a) := measurableSet_lt measurable_const
    (continuous_const.inner continuous_id).measurable
  have pair a b (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
      μ.real (A a ∩ A b)=1/4+arcsin (inner ℝ a b)/(2*π) := stdGaussian_pos_pos ha hb
  have half a (ha : ‖a‖ = 1) : μ.real (A a) = 1/2 := by
    have h := pair a a ha ha; rw [inter_self, real_inner_self_eq_norm_sq, ha] at h
    rw [h]; norm_num [arcsin_one]; field_simp; ring
  let neg := LinearIsometryEquiv.neg ℝ (E := E)
  have same : μ.real N = μ.real T := by
    have trans : μ.map neg=μ := stdGaussian_map _
    have zero a (ha : ‖a‖ = 1) : ∀ᵐ x ∂μ, inner ℝ a x ≠ 0 := by
      rw [ae_iff]; simpa using stdGaussian_inner_eq_zero ha
    have eq : N =ᵐ[μ] neg ⁻¹' T := by
      filter_upwards [zero u hu,zero v hv,zero w hw] with x h1 h2 h3
      change (¬ ((0 < inner ℝ u x ∨ 0 < inner ℝ v x) ∨ 0 < inner ℝ w x)) ↔
        (0 < inner ℝ u (-x) ∧ 0 < inner ℝ v (-x)) ∧ 0 < inner ℝ w (-x)
      simp only [inner_neg_right,neg_pos]; grind
    rw [measureReal_congr eq,← map_measureReal_apply neg.continuous.measurable
      (((am u).inter (am v)).inter (am w)),trans]
  have total := measureReal_add_measureReal_compl (μ := μ) (((am u).union (am v)).union (am w))
  rw [probReal_univ] at total; change _ + μ.real N=1 at total; rw [same] at total
  have uv := measureReal_union_add_inter (μ := μ) (s := A u) (am v)
  have uvw := measureReal_union_add_inter (μ := μ) (s := A u ∪ A v) (am w)
  have both := measureReal_union_add_inter (μ := μ) (s := A u ∩ A w) ((am v).inter (am w))
  rw [union_inter_distrib_right] at uvw
  have rearr : (A u ∩ A w) ∩ (A v ∩ A w)=T := by ext x; simp [T]; tauto
  rw [rearr] at both
  have val : μ.real T = 1/8+(arcsin (inner ℝ u v)+arcsin (inner ℝ u w)+
      arcsin (inner ℝ v w))/(4*π) := by
    rw [half u hu,half v hv,pair u v hu hv] at uv
    rw [half w hw] at uvw; rw [pair u w hu hw,pair v w hv hw] at both
    field_simp [pi_ne_zero] at uv both ⊢
    nlinarith only [uv,both,congrArg (· * π) uvw,congrArg (· * π) total]
  convert val using 2; ext x; simp [T,A,and_assoc]

end MathlibExt.Probability
