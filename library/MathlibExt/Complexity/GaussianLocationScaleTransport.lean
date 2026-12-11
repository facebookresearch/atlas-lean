/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

/-- **A common standard Gaussian uniquely minimizes quadratic cost in standardized coordinates.**
Take any coupling $Z,W$ of two standard normal marginals and two locations $a,b$ with positive
scales $s,t$. The cost of transporting $a+sZ$ to $b+tW$ is $(a-b)^2+(s-t)^2$ plus
$st\,\mathbb E[(Z-W)^2]$. Sharing the same normal attains the minimum; equality for any
coupling forces $Z=W$ almost surely.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, introduces the standard Gaussian law. For two
affine images of standard Gaussian marginals with positive scales, the exact squared transport
cost, its deficit for every standardized coupling and the equality condition are proved here. -/
theorem gaussian_location_scale_transport {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z W : Ω → ℝ) (hz : HasLaw Z (gaussianReal 0 1) μ)
    (hw : HasLaw W (gaussianReal 0 1) μ) (a b s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    let base := (a-b)^2+(s-t)^2
    let cost := fun (X Y : Ω → ℝ) => ∫ ω,(a+s*X ω-(b+t*Y ω))^2 ∂μ
    cost Z W=base+s*t*(∫ ω,(Z ω-W ω)^2 ∂μ) ∧ cost Z Z=base ∧
      base ≤ cost Z W ∧ (cost Z W=base ↔ Z=ᵐ[μ] W) := by
  intro base cost
  have moments (X : Ω → ℝ) (law : HasLaw X (gaussianReal 0 1) μ) :
      MemLp X 2 μ ∧ (∫ ω,X ω ∂μ)=0 ∧ (∫ ω,X ω^2 ∂μ)=1 := by
    have v := variance_eq_integral (μ := gaussianReal 0 1) (X := fun x : ℝ => x)
      measurable_id.aemeasurable
    simp only [variance_fun_id_gaussianReal,integral_id_gaussianReal,sub_zero,NNReal.coe_one] at v
    refine ⟨law.memLp (memLp_id_gaussianReal 2),law.integral_eq.trans integral_id_gaussianReal,?_⟩
    exact (law.integral_comp (f := fun x : ℝ => x^2) (by fun_prop)).trans v.symm
  have calcCost (Y : Ω → ℝ) (hy : HasLaw Y (gaussianReal 0 1) μ) :
      cost Z Y=base+s*t*(∫ ω,(Z ω-Y ω)^2 ∂μ) := by
    obtain ⟨z2,zm,zs⟩ := moments Z hz; obtain ⟨y2,ym,ys⟩ := moments Y hy
    have zi := z2.integrable (by norm_num : 1 ≤ (2:ℝ≥0∞))
    have yi := y2.integrable (by norm_num : 1 ≤ (2:ℝ≥0∞))
    have diff : Integrable (fun ω => (Z ω-Y ω)^2) μ := (z2.sub y2).integrable_sq
    have e ω : (a+s*Z ω-(b+t*Y ω))^2=(a-b)^2+(2*(a-b)*s)*Z ω+(-2*(a-b)*t)*Y ω+
        (s*(s-t))*Z ω^2+(t*(t-s))*Y ω^2+(s*t)*(Z ω-Y ω)^2 := by ring
    dsimp only [cost]; simp_rw [e]
    rw [integral_add,integral_add,integral_add,integral_add,integral_add]
    · simp_rw [integral_const_mul,integral_const,zm,ym,zs,ys]; simp [base]; ring
    all_goals repeat first
      | exact z2.integrable_sq.const_mul _
      | exact y2.integrable_sq.const_mul _
      | exact diff.const_mul _
      | exact zi.const_mul _
      | exact yi.const_mul _
      | exact integrable_const _
      | apply Integrable.add
  have gap := calcCost W hw
  have nn := mul_nonneg (mul_pos hs ht).le (integral_nonneg (μ := μ) (fun ω => sq_nonneg (Z ω-W ω)))
  refine ⟨gap,by rw [calcCost Z hz]; simp,by linarith only [gap,nn],?_⟩
  have i : Integrable (fun ω => (Z ω-W ω)^2) μ :=
    ((moments Z hz).1.sub (moments W hw).1).integrable_sq
  rw [gap,add_eq_left,mul_eq_zero,integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) i]
  simp only [(mul_pos hs ht).ne',false_or]
  exact ⟨fun h => h.mono fun ω e => sub_eq_zero.mp (sq_eq_zero_iff.mp e),
    fun h => h.mono fun ω e => by simp [e]⟩

end MathlibExt.Probability
